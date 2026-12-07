import ShrincsGolfCandidate.M167_2832.Machine.VfCommonHelpers

/-!
# `M167_2832` `H_msg` Gate Check Proof (`VfCheckHMsgProof.lean`)

Proves `checkHMsg_spec` (`CODE_check_hmsg`, 40 insns, `≤ 60` cyc, zero memory writes):
exact match to `hMsgCond hAns`, returning `a0 = 1`, `a1 = hMsgGateVal hAns % HMSG_T_MSG`,
`a2 = (mkGoodDigestOfAns hAns).lf3.val`, `a3 = (mkGoodDigestOfAns hAns).lf2.val` on pass,
and `a0 = 0` on fail.
-/

namespace ShrincsGolfCandidate.M167_2832.Machine.VfCheckHMsgProof

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.M167_2832.Machine.Images
open ShrincsGolfCandidate.M167_2832.Machine.AutoLayout
open ShrincsGolfCandidate.M167_2832.Machine.Base
open ShrincsGolfCandidate.M167_2832.Machine.Rodata
open ShrincsGolfCandidate.M167_2832.Machine.VfCommonHelpers

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

/-- Clobber list for `check_hmsg` and `decode_hmsg_fields` (caller-saved only, preserving `x1` and `sp`). -/
def hmsgClob : List Reg :=
  [.x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x28, .x29, .x30, .x31]

abbrev sliceCode (code : List (BitVec 32)) (start len : Nat) : List (BitVec 32) :=
  (code.drop start).take len

/-! ### Shared bit-arithmetic helpers for `H_msg` -/

theorem bv_or_shift_eq_add_nat {a b s : Nat} (ha : a < 2 ^ s) (hs : s ≤ 64) (hb : b * 2 ^ s < 2 ^ 64) :
    (BitVec.ofNat 64 b <<< s) ||| BitVec.ofNat 64 a = BitVec.ofNat 64 (b * 2 ^ s + a) := by
  rw [BitVec.or_comm, bv_or_shift_eq_add ha hs hb, Nat.add_comm]

theorem bv_shr_and_mask_eq (w : Word) (sh k : Nat) (_hsh : sh < 64) (hk : k < 64) :
    (w >>> sh) &&& BitVec.ofNat 64 (2 ^ k - 1) = BitVec.ofNat 64 ((w.toNat / 2 ^ sh) % 2 ^ k) := by
  rw [bv_and_mask_eq _ k hk, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

theorem accessValid_hout (off : Nat) (hoff : off = 0 ∨ off = 8 ∨ off = 16 ∨ off = 24) :
    accessValid (ADDR_HOUT + signExtend12 (BitVec.ofNat 12 off)) 8 = true := by
  rcases hoff with rfl | rfl | rfl | rfl <;> decide

theorem accessValid_hmsg_ro (off : Nat)
    (hoff : off = 0 ∨ off = 8 ∨ off = 16 ∨ off = 24 ∨ off = 32 ∨ off = 40 ∨ off = 48 ∨ off = 56) :
    accessValid (DATA_BASE + RO_HMSG_CONSTS + signExtend12 (BitVec.ofNat 12 off)) 8 = true := by
  rcases hoff with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem hmsg_gate_no_ovf {rem54 w2 : Nat}
    (h1 : rem54 < HMSG_M1_LIM) (h2 : w2 < HMSG_M2_LIM) :
    (rem54 / HMSG_M1_BASE) * HMSG_Q2 < 2 ^ 64 ∧
    (rem54 / HMSG_M1_BASE) * HMSG_Q2 + w2 / HMSG_NM5 < 2 ^ 64 := by
  have h1' : rem54 < HMSG_Q1 * HMSG_M1_BASE := h1
  have h2' : w2 < HMSG_Q2 * HMSG_NM5 := h2
  have hq1 : rem54 / HMSG_M1_BASE < HMSG_Q1 := by
    rw [Nat.mul_comm] at h1'
    exact (Nat.div_lt_iff_lt_mul (by decide : 0 < HMSG_M1_BASE)).mpr h1'
  have hq2 : w2 / HMSG_NM5 < HMSG_Q2 := by
    rw [Nat.mul_comm] at h2'
    exact (Nat.div_lt_iff_lt_mul (by decide : 0 < HMSG_NM5)).mpr h2'
  have hprod : HMSG_Q1 * HMSG_Q2 < 2 ^ 64 := by decide
  have hmul : (rem54 / HMSG_M1_BASE + 1) * HMSG_Q2 ≤ HMSG_Q1 * HMSG_Q2 :=
    Nat.mul_le_mul_right _ hq1
  rw [Nat.add_mul, Nat.one_mul] at hmul
  omega

private theorem hmsg_posHi_div961 (v1 : Nat) :
    (v1 % HMSG_POS_ODD) / 961 = ((v1 % HMSG_POS_ODD) / (31 * 31)) % 13 := by
  set p := v1 % HMSG_POS_ODD
  have hlt : p < 12493 := Nat.mod_lt _ (by decide)
  rw [show 31 * 31 = 961 from rfl, Nat.mod_eq_of_lt (by omega)]

/-! ### Symbolic Blocks for `CODE_check_hmsg` (`0x1404`, 40 insns) -/

private def chmB0 : List (BitVec 32) := sliceCode CODE_check_hmsg 0 6
private def chmB1 : List (BitVec 32) := sliceCode CODE_check_hmsg 6 3
private def chmB2 : List (BitVec 32) := sliceCode CODE_check_hmsg 9 2
private def chmB3 : List (BitVec 32) := sliceCode CODE_check_hmsg 11 9
private def chmB4 : List (BitVec 32) := sliceCode CODE_check_hmsg 20 15
private def chmFail : List (BitVec 32) := sliceCode CODE_check_hmsg 36 1

shrincs_block chmSym0    := symRun {} chmB0   0x1000#64 12
shrincs_block chmSym1    := symRun {} chmB1   0x1000#64 6
shrincs_block chmSym2    := symRun {} chmB2   0x1000#64 4
shrincs_block chmSym3    := symRun {} chmB3   0x1000#64 12
shrincs_block chmSym4    := symRun {} chmB4   0x1000#64 20
shrincs_block chmSymFail := symRun {} chmFail 0x1000#64 4

private theorem chmIndep0    : allPcIndep chmB0   = true := rfl
private theorem chmIndep1    : allPcIndep chmB1   = true := rfl
private theorem chmIndep2    : allPcIndep chmB2   = true := rfl
private theorem chmIndep3    : allPcIndep chmB3   = true := rfl
private theorem chmIndep4    : allPcIndep chmB4   = true := rfl
private theorem chmIndepFail : allPcIndep chmFail = true := rfl

private theorem chmMem0    : chmSym0.res.st.mem    = [] := rfl
private theorem chmMem1    : chmSym1.res.st.mem    = [] := rfl
private theorem chmMem2    : chmSym2.res.st.mem    = [] := rfl
private theorem chmMem3    : chmSym3.res.st.mem    = [] := rfl
private theorem chmMem4    : chmSym4.res.st.mem    = [] := rfl
private theorem chmMemFail : chmSymFail.res.st.mem = [] := rfl

private theorem chmFail_spec {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_check_hmsg)
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * 36)) :
    ∃ t : MachineState,
      Steps image s 2 2 t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x10 = 0#64 ∧
      RegsPreserved [.x10] s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have hsub : CodeAt image (base + BitVec.ofNat 64 (4 * 36)) chmFail := by
    simpa [chmFail] using CodeAt.sub hcode 36 1 (by decide)
  have hst := symRun_reloc chmSymFail chmIndepFail hsub s hpc
    (by simp [Result.obligs, chmSymFail.res, Oblig.all])
  set u1 := chmSymFail.res.st.toState s _ with hu1
  have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 37) := by
    simp only [hu1, SymState.toState_pc, chmSymFail.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
  have hret := Steps.of_ret hcode 37 rfl u1 hu1pc
  have hreg1 : RegsPreserved [.x10] s u1 := SymState.regsPreserved (by decide) s _
  have hmem1 : ∀ a, u1.getMem a = s.getMem a := SymState.memEq_of_nil chmMemFail s _
  refine ⟨u1.setPC (u1.getReg .x1 &&& ~~~1#64),
    Steps.of_eq (hst.trans hret) (by simp [chmSymFail.res]) (by simp [chmSymFail.res]),
    by change u1.getReg .x1 &&& ~~~1#64 = _; rw [hreg1 .x1 (by decide)],
    by rw [MachineState.getReg_setPC]; simp [hu1, chmSymFail.res, RegFile.get, E.eval],
    fun r hr => by rw [MachineState.getReg_setPC]; exact hreg1 r hr,
    fun a => by rw [MachineState.getMem_setPC]; exact hmem1 a⟩

/-- Complete specification of `CODE_check_hmsg` (`0x1404`, 40 insns).
    Zero memory writes; `≤ 60` cycles; exact match to `hMsgCond hAns`. -/
theorem checkHMsg_spec {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_check_hmsg)
    (s : MachineState) (hro : RodataAt s) (hpc : s.pc = base)
    (hAns : BitVec 256)
    (hw0 : s.getMem ADDR_HOUT = hMsgW0 hAns)
    (hw1 : s.getMem (ADDR_HOUT + 8#64) = hMsgW1 hAns)
    (hw2 : s.getMem (ADDR_HOUT + 16#64) = hMsgW2 hAns)
    (hw3 : s.getMem (ADDR_HOUT + 24#64) = hMsgW3 hAns) :
    ∃ t : MachineState, ∃ k cyc : Nat,
      k ≤ 40 ∧ cyc ≤ 60 ∧
      Steps image s k cyc t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      (if hMsgCond hAns then
        t.getReg .x10 = 1#64 ∧
        t.getReg .x11 = BitVec.ofNat 64 (hMsgGateVal hAns % HMSG_T_MSG) ∧
        t.getReg .x12 = BitVec.ofNat 64 (mkGoodDigestOfAns hAns).lf3.val ∧
        t.getReg .x13 = BitVec.ofNat 64 (mkGoodDigestOfAns hAns).lf2.val
      else
        t.getReg .x10 = 0#64) ∧
      RegsPreserved hmsgClob s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have hc := hro.hmsgConsts
  have hro_c0 : s.getMem (DATA_BASE + RO_HMSG_CONSTS) = BitVec.ofNat 64 HMSG_M1_LIM := hc.1
  have hro_c1 : s.getMem (DATA_BASE + RO_HMSG_CONSTS + 8#64) = BitVec.ofNat 64 HMSG_M2_LIM := hc.2.1
  have hro_c2 : s.getMem (DATA_BASE + RO_HMSG_CONSTS + 16#64) = BitVec.ofNat 64 HMSG_M1_BASE := hc.2.2.1
  have hro_c3 : s.getMem (DATA_BASE + RO_HMSG_CONSTS + 24#64) = BitVec.ofNat 64 HMSG_NM5 := hc.2.2.2.1
  have hro_c4 : s.getMem (DATA_BASE + RO_HMSG_CONSTS + 32#64) = BitVec.ofNat 64 HMSG_Q2 := hc.2.2.2.2.1
  have hro_c5 : s.getMem (DATA_BASE + RO_HMSG_CONSTS + 40#64) = BitVec.ofNat 64 HMSG_GATE_LIM := hc.2.2.2.2.2.1
  have hro_c6 : s.getMem (DATA_BASE + RO_HMSG_CONSTS + 48#64) = BitVec.ofNat 64 HMSG_T_MSG := hc.2.2.2.2.2.2.1
  have hro_c7 : s.getMem (DATA_BASE + RO_HMSG_CONSTS + 56#64) = BitVec.ofNat 64 HMSG_POS_ODD := hc.2.2.2.2.2.2.2
  have hw0' : s.getMem (4096#64 + 64#64) = hMsgW0 hAns := by rw [show (4096#64 + 64#64 : Word) = ADDR_HOUT from rfl]; exact hw0
  have hw1' : s.getMem (4096#64 + 72#64) = hMsgW1 hAns := by rw [show (4096#64 + 72#64 : Word) = ADDR_HOUT + 8#64 from rfl]; exact hw1
  have hw2' : s.getMem (4096#64 + 80#64) = hMsgW2 hAns := by rw [show (4096#64 + 80#64 : Word) = ADDR_HOUT + 16#64 from rfl]; exact hw2
  have hw3' : s.getMem (4096#64 + 88#64) = hMsgW3 hAns := by rw [show (4096#64 + 88#64 : Word) = ADDR_HOUT + 24#64 from rfl]; exact hw3
  have hro_c0' : s.getMem (16777216#64 + 18446744073709549856#64) = BitVec.ofNat 64 HMSG_M1_LIM := by rw [show (16777216#64 + 18446744073709549856#64 : Word) = DATA_BASE + RO_HMSG_CONSTS from rfl]; exact hro_c0
  have hro_c1' : s.getMem (16777216#64 + 18446744073709549864#64) = BitVec.ofNat 64 HMSG_M2_LIM := by rw [show (16777216#64 + 18446744073709549864#64 : Word) = DATA_BASE + RO_HMSG_CONSTS + 8#64 from rfl]; exact hro_c1
  have hro_c2' : s.getMem (16777216#64 + 18446744073709549872#64) = BitVec.ofNat 64 HMSG_M1_BASE := by rw [show (16777216#64 + 18446744073709549872#64 : Word) = DATA_BASE + RO_HMSG_CONSTS + 16#64 from rfl]; exact hro_c2
  have hro_c3' : s.getMem (16777216#64 + 18446744073709549880#64) = BitVec.ofNat 64 HMSG_NM5 := by rw [show (16777216#64 + 18446744073709549880#64 : Word) = DATA_BASE + RO_HMSG_CONSTS + 24#64 from rfl]; exact hro_c3
  have hro_c4' : s.getMem (16777216#64 + 18446744073709549888#64) = BitVec.ofNat 64 HMSG_Q2 := by rw [show (16777216#64 + 18446744073709549888#64 : Word) = DATA_BASE + RO_HMSG_CONSTS + 32#64 from rfl]; exact hro_c4
  have hro_c5' : s.getMem (16777216#64 + 18446744073709549896#64) = BitVec.ofNat 64 HMSG_GATE_LIM := by rw [show (16777216#64 + 18446744073709549896#64 : Word) = DATA_BASE + RO_HMSG_CONSTS + 40#64 from rfl]; exact hro_c5
  have hro_c6' : s.getMem (16777216#64 + 18446744073709549904#64) = BitVec.ofNat 64 HMSG_T_MSG := by rw [show (16777216#64 + 18446744073709549904#64 : Word) = DATA_BASE + RO_HMSG_CONSTS + 48#64 from rfl]; exact hro_c6
  have hro_c7' : s.getMem (16777216#64 + 18446744073709549912#64) = BitVec.ofNat 64 HMSG_POS_ODD := by rw [show (16777216#64 + 18446744073709549912#64 : Word) = DATA_BASE + RO_HMSG_CONSTS + 56#64 from rfl]; exact hro_c7
  have hrem54_eq : (hMsgW1 hAns) >>> 10 = BitVec.ofNat 64 (hMsgRem54 hAns) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, bv_ofNat_toNat_of_lt]
    · rfl
    · have := (hMsgW1 hAns).isLt; unfold hMsgRem54; omega
  have hrem54_lt64 : hMsgRem54 hAns < 2 ^ 64 := by
    have := (hMsgW1 hAns).isLt; unfold hMsgRem54; omega
  -- `[0..7]` chmB0
  have hsub0 : CodeAt image base chmB0 := by simpa [chmB0, sliceCode] using CodeAt.sub hcode 0 6 (by decide)
  have hobl0 : chmSym0.res.obligs s := by
    simp [Result.obligs, chmSym0.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval]
  have hst0 := symRun_reloc chmSym0 chmIndep0 hsub0 s hpc hobl0
  set u1 := chmSym0.res.st.toState s _ with hu1
  have hmem1 : ∀ a, u1.getMem a = s.getMem a := SymState.memEq_of_nil chmMem0 s _
  have hreg1 : RegsPreserved [.x5, .x6, .x7, .x14] s u1 := SymState.regsPreserved (by decide) s _
  have h4168 : s.getMem 4168#64 = hMsgW1 hAns := hw1'
  have hro0_lit : s.getMem 16775456#64 = BitVec.ofNat 64 HMSG_M1_LIM := hro_c0'
  have hu1_5 : u1.getReg .x5 = 0x1000#64 := by
    simp only [hu1, SymState.toState_getReg, chmSym0.res, RegFile.get, E.eval, BinOp.eval]
  have hu1_6 : u1.getReg .x6 = 0x1000000#64 := by
    simp only [hu1, SymState.toState_getReg, chmSym0.res, RegFile.get, E.eval, BinOp.eval]
  have hu1_14 : u1.getReg .x14 = BitVec.ofNat 64 (hMsgRem54 hAns) := by
    simp only [hu1, SymState.toState_getReg, chmSym0.res, RegFile.get, E.eval, BinOp.eval,
      h4168, show (10#64 : Word).toNat % 64 = 10 from rfl, hrem54_eq]
  have hc1_cmp : (!(BitVec.ofNat 64 (hMsgRem54 hAns)).ult (BitVec.ofNat 64 HMSG_M1_LIM)) =
      decide (HMSG_M1_LIM ≤ hMsgRem54 hAns) := by
    rw [bv_uge_eq, bv_ofNat_toNat_of_lt (by decide), bv_ofNat_toNat_of_lt hrem54_lt64]
  by_cases h1 : hMsgRem54 hAns < HMSG_M1_LIM
  · -- Condition 1 holds: `[8..10]` chmB1
    have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 6) := by
      simp only [hu1, SymState.toState_pc, chmSym0.res, E.eval, BinOp.eval, CmpOp.eval,
        h4168, hro0_lit, show (10#64 : Word).toNat % 64 = 10 from rfl, hrem54_eq, hc1_cmp,
        decide_eq_false (by omega : ¬ HMSG_M1_LIM ≤ hMsgRem54 hAns), Bool.false_eq_true, ↓reduceIte]
      exact bv_reloc_eq base _ _ rfl
    have hsub1 : CodeAt image (base + BitVec.ofNat 64 (4 * 6)) chmB1 := by
      simpa [chmB1] using CodeAt.sub hcode 6 3 (by decide)
    have hobl1 : chmSym1.res.obligs u1 := by
      simp only [Result.obligs, chmSym1.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
        hu1_5, hu1_6, and_true]
      exact ⟨accessValid_hout 16 (by simp), accessValid_hmsg_ro 8 (by simp)⟩
    have hst1 := symRun_reloc chmSym1 chmIndep1 hsub1 u1 hu1pc hobl1
    set u2 := chmSym1.res.st.toState u1 _ with hu2
    have hmem2 : ∀ a, u2.getMem a = s.getMem a := fun a => by rw [SymState.memEq_of_nil chmMem1, hmem1]
    have hreg2 : RegsPreserved [.x15, .x28] u1 u2 := SymState.regsPreserved (by decide) u1 _
    have hreg_s2 : RegsPreserved [.x5, .x6, .x7, .x14, .x15, .x28] s u2 :=
      (hreg1.mono (by decide)).trans (hreg2.mono (by decide)) (fun _ h => h) (fun _ h => h)
    have hu2_5 : u2.getReg .x5 = 0x1000#64 := by rw [hreg2 .x5 (by decide), hu1_5]
    have hu2_6 : u2.getReg .x6 = 0x1000000#64 := by rw [hreg2 .x6 (by decide), hu1_6]
    have hu2_14 : u2.getReg .x14 = BitVec.ofNat 64 (hMsgRem54 hAns) := by rw [hreg2 .x14 (by decide), hu1_14]
    have hu2_15 : u2.getReg .x15 = hMsgW2 hAns := by
      simp only [hu2, SymState.toState_getReg, chmSym1.res, RegFile.get, E.eval, BinOp.eval,
        hu1_5, show signExtend12 16#12 = 16#64 from rfl, hmem1, hw2']
    have hu2_28 : u2.getReg .x28 = BitVec.ofNat 64 HMSG_M2_LIM := by
      simp only [hu2, SymState.toState_getReg, chmSym1.res, RegFile.get, E.eval, BinOp.eval,
        hu1_6, show signExtend12 8#12 = 8#64 from rfl, hmem1, hro_c1']
    have hc2_cmp : (!(hMsgW2 hAns).ult (BitVec.ofNat 64 HMSG_M2_LIM)) =
        decide (HMSG_M2_LIM ≤ (hMsgW2 hAns).toNat) := by
      rw [bv_uge_eq, bv_ofNat_toNat_of_lt (by decide)]
    by_cases h2 : (hMsgW2 hAns).toNat < HMSG_M2_LIM
    · -- Condition 2 holds: `[11..12]` chmB2
      have hu2pc : u2.pc = base + BitVec.ofNat 64 (4 * 9) := by
        simp only [hu2, SymState.toState_pc, chmSym1.res, E.eval, BinOp.eval, CmpOp.eval,
          hu1_5, hu1_6, show signExtend12 16#12 = 16#64 from rfl,
          show signExtend12 8#12 = 8#64 from rfl, hmem1, hw2', hro_c1', hc2_cmp,
          decide_eq_false (by omega : ¬ HMSG_M2_LIM ≤ (hMsgW2 hAns).toNat), Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_off base _ _ _ rfl
      have hsub2 : CodeAt image (base + BitVec.ofNat 64 (4 * 9)) chmB2 := by
        simpa [chmB2] using CodeAt.sub hcode 9 2 (by decide)
      have hobl2 : chmSym2.res.obligs u2 := by
        simp only [Result.obligs, chmSym2.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
          hu2_5, and_true]
        exact accessValid_hout 24 (by simp)
      have hst2 := symRun_reloc chmSym2 chmIndep2 hsub2 u2 hu2pc hobl2
      set u3 := chmSym2.res.st.toState u2 _ with hu3
      have hmem3 : ∀ a, u3.getMem a = s.getMem a := fun a => by rw [SymState.memEq_of_nil chmMem2, hmem2]
      have hreg3 : RegsPreserved [.x16] u2 u3 := SymState.regsPreserved (by decide) u2 _
      have hreg_s3 : RegsPreserved [.x5, .x6, .x7, .x14, .x15, .x16, .x28] s u3 :=
        (hreg_s2.mono (by decide)).trans (hreg3.mono (by decide)) (fun _ h => h) (fun _ h => h)
      have hu3_5 : u3.getReg .x5 = 0x1000#64 := by rw [hreg3 .x5 (by decide), hu2_5]
      have hu3_6 : u3.getReg .x6 = 0x1000000#64 := by rw [hreg3 .x6 (by decide), hu2_6]
      have hu3_14 : u3.getReg .x14 = BitVec.ofNat 64 (hMsgRem54 hAns) := by rw [hreg3 .x14 (by decide), hu2_14]
      have hu3_15 : u3.getReg .x15 = hMsgW2 hAns := by rw [hreg3 .x15 (by decide), hu2_15]
      have hc3_cmp : (!(hMsgW3 hAns).ult (BitVec.ofNat 64 HMSG_M2_LIM)) =
          decide (HMSG_M2_LIM ≤ (hMsgW3 hAns).toNat) := by
        rw [bv_uge_eq, bv_ofNat_toNat_of_lt (by decide)]
      by_cases h3 : (hMsgW3 hAns).toNat < HMSG_M2_LIM
      · -- Condition 3 holds: `[13..21]` chmB3
        have hu3pc : u3.pc = base + BitVec.ofNat 64 (4 * 11) := by
          simp only [hu3, SymState.toState_pc, chmSym2.res, E.eval, BinOp.eval, CmpOp.eval,
            hu2_5, hu2_28, show signExtend12 24#12 = 24#64 from rfl, hmem2, hw3', hc3_cmp,
            decide_eq_false (by omega : ¬ HMSG_M2_LIM ≤ (hMsgW3 hAns).toNat), Bool.false_eq_true, ↓reduceIte]
          exact bv_reloc_off base _ _ _ rfl
        have hsub3 : CodeAt image (base + BitVec.ofNat 64 (4 * 11)) chmB3 := by
          simpa [chmB3] using CodeAt.sub hcode 11 9 (by decide)
        have hobl3 : chmSym3.res.obligs u3 := by
          simp only [Result.obligs, chmSym3.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
            hu3_6, and_true]
          exact ⟨accessValid_hmsg_ro 16 (by simp), accessValid_hmsg_ro 24 (by simp),
            accessValid_hmsg_ro 32 (by simp), accessValid_hmsg_ro 40 (by simp)⟩
        have hst3 := symRun_reloc chmSym3 chmIndep3 hsub3 u3 hu3pc hobl3
        set u4 := chmSym3.res.st.toState u3 _ with hu4
        have hmem4 : ∀ a, u4.getMem a = s.getMem a := fun a => by rw [SymState.memEq_of_nil chmMem3, hmem3]
        have hreg4 : RegsPreserved [.x7, .x17, .x28, .x29, .x30, .x31] u3 u4 := SymState.regsPreserved (by decide) u3 _
        have hreg_s4 : RegsPreserved hmsgClob s u4 :=
          (hreg_s3.mono (by decide)).trans (hreg4.mono (by decide)) (fun _ h => h) (fun _ h => h)
        have hgate_ovf := hmsg_gate_no_ovf h1 h2
        have hdiv1 : rv64_divu (BitVec.ofNat 64 (hMsgRem54 hAns)) (BitVec.ofNat 64 HMSG_M1_BASE) =
            BitVec.ofNat 64 (hMsgRem54 hAns / HMSG_M1_BASE) :=
          rv64_divu_ofNat _ _ hrem54_lt64 (by decide) (by decide)
        have hdiv2 : rv64_divu (hMsgW2 hAns) (BitVec.ofNat 64 HMSG_NM5) =
            BitVec.ofNat 64 ((hMsgW2 hAns).toNat / HMSG_NM5) := by
          have h := rv64_divu_ofNat (hMsgW2 hAns).toNat HMSG_NM5 (hMsgW2 hAns).isLt (by decide) (by decide)
          simpa [BitVec.ofNat_toNat] using h
        have hG_eq : rv64_divu (BitVec.ofNat 64 (hMsgRem54 hAns)) (BitVec.ofNat 64 HMSG_M1_BASE) *
            BitVec.ofNat 64 HMSG_Q2 + rv64_divu (hMsgW2 hAns) (BitVec.ofNat 64 HMSG_NM5) =
            BitVec.ofNat 64 (hMsgGateVal hAns) := by
          rw [hdiv1, hdiv2, bv_ofNat_mul, bv_ofNat_add]; rfl
        have hu4_30 : u4.getReg .x30 = BitVec.ofNat 64 (hMsgGateVal hAns) := by
          simp only [hu4, SymState.toState_getReg, chmSym3.res, RegFile.get, E.eval, BinOp.eval,
            hu3_6, hu3_14, hu3_15, show signExtend12 16#12 = 16#64 from rfl,
            show signExtend12 24#12 = 24#64 from rfl, show signExtend12 32#12 = 32#64 from rfl,
            hmem3, hro_c2', hro_c3', hro_c4', hG_eq]
        have hu4_5 : u4.getReg .x5 = 0x1000#64 := by rw [hreg4 .x5 (by decide), hu3_5]
        have hu4_6 : u4.getReg .x6 = 0x1000000#64 := by rw [hreg4 .x6 (by decide), hu3_6]
        have hu4_14 : u4.getReg .x14 = BitVec.ofNat 64 (hMsgRem54 hAns) := by rw [hreg4 .x14 (by decide), hu3_14]
        have hu4_29 : u4.getReg .x29 = BitVec.ofNat 64 HMSG_M1_BASE := by
          simp only [hu4, SymState.toState_getReg, chmSym3.res, RegFile.get, E.eval, BinOp.eval,
            hu3_6, show signExtend12 16#12 = 16#64 from rfl, hmem3, hro_c2']
        have hc4_cmp : (!(BitVec.ofNat 64 (hMsgGateVal hAns)).ult (BitVec.ofNat 64 HMSG_GATE_LIM)) =
            decide (HMSG_GATE_LIM ≤ hMsgGateVal hAns) := by
          rw [bv_uge_eq, bv_ofNat_toNat_of_lt (by decide),
            bv_ofNat_toNat_of_lt (show hMsgGateVal hAns < 2 ^ 64 from hgate_ovf.2)]
        by_cases h4 : hMsgGateVal hAns < HMSG_GATE_LIM
        · -- All 4 conditions hold: `[22..36]` chmB4 + `[37]` ret
          have hcond : hMsgCond hAns := ⟨h1, h2, h3, h4⟩
          have hu4pc : u4.pc = base + BitVec.ofNat 64 (4 * 20) := by
            simp only [hu4, SymState.toState_pc, chmSym3.res, E.eval, BinOp.eval, CmpOp.eval,
              hu3_6, hu3_14, hu3_15, show signExtend12 16#12 = 16#64 from rfl,
              show signExtend12 24#12 = 24#64 from rfl, show signExtend12 32#12 = 32#64 from rfl,
              show signExtend12 40#12 = 40#64 from rfl, hmem3, hro_c2', hro_c3', hro_c4', hro_c5',
              hG_eq, hc4_cmp, decide_eq_false (by omega : ¬ HMSG_GATE_LIM ≤ hMsgGateVal hAns),
              Bool.false_eq_true, ↓reduceIte]
            exact bv_reloc_off base _ _ _ rfl
          have hsub4 : CodeAt image (base + BitVec.ofNat 64 (4 * 20)) chmB4 := by
            simpa [chmB4] using CodeAt.sub hcode 20 15 (by decide)
          have hobl4 : chmSym4.res.obligs u4 := by
            simp only [Result.obligs, chmSym4.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
              hu4_5, hu4_6, and_true]
            exact ⟨accessValid_hmsg_ro 48 (by simp), accessValid_hmsg_ro 56 (by simp),
              accessValid_hout 0 (by simp)⟩
          have hst4 := symRun_reloc chmSym4 chmIndep4 hsub4 u4 hu4pc hobl4
          set u5 := chmSym4.res.st.toState u4 _ with hu5
          have hu5pc : u5.pc = base + BitVec.ofNat 64 (4 * 35) := by
            simp only [hu5, SymState.toState_pc, chmSym4.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
          have hmem5 : ∀ a, u5.getMem a = s.getMem a := fun a => by rw [SymState.memEq_of_nil chmMem4, hmem4]
          have hreg5 : RegsPreserved hmsgClob u4 u5 := SymState.regsPreserved (by decide) u4 _
          have hregAll : RegsPreserved hmsgClob s u5 := hreg_s4.trans hreg5 (fun _ h => h) (fun _ h => h)
          have hret := Steps.of_ret hcode 35 rfl u5 hu5pc
          have hu5_11 : u5.getReg .x11 = BitVec.ofNat 64 (hMsgGateVal hAns % HMSG_T_MSG) := by
            simp only [hu5, SymState.toState_getReg, chmSym4.res, RegFile.get, E.eval, BinOp.eval,
              hu4_6, hu4_30, show signExtend12 48#12 = 48#64 from rfl, hmem4, hro_c6']
            exact rv64_remu_ofNat _ _ hgate_ovf.2 (by decide) (by decide)
          have hu5_12 : u5.getReg .x12 = BitVec.ofNat 64 (mkGoodDigestOfAns hAns).lf3.val := by
            simp only [hu5, SymState.toState_getReg, chmSym4.res, RegFile.get, E.eval, BinOp.eval,
              hu4_5, hu4_6, hu4_14, hu4_29, show signExtend12 56#12 = 56#64 from rfl,
              show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero, hmem4, hro_c7', hw0',
              show (961#64 : Word) = BitVec.ofNat 64 961 from rfl,
              show (31#64 : Word) = BitVec.ofNat 64 (2 ^ 5 - 1) from rfl,
              show (19#64 : Word).toNat % 64 = 19 from rfl,
              show (5#64 : Word).toNat % 64 = 5 from rfl]
            rw [rv64_remu_ofNat _ _ hrem54_lt64 (by decide) (by decide),
              rv64_remu_ofNat _ _ (lt_trans (Nat.mod_lt _ (by decide : 0 < HMSG_M1_BASE)) (by decide : HMSG_M1_BASE < 2 ^ 64)) (by decide) (by decide),
              rv64_divu_ofNat _ _ (lt_trans (Nat.mod_lt _ (by decide : 0 < HMSG_POS_ODD)) (by decide : HMSG_POS_ODD < 2 ^ 64)) (by decide) (by decide),
              bv_shr_and_mask_eq (hMsgW0 hAns) 19 5 (by decide) (by decide)]
            have hhi_lt : ((hMsgRem54 hAns % HMSG_M1_BASE) % HMSG_POS_ODD) / 961 < 13 := by
              have hlt := Nat.mod_lt (hMsgRem54 hAns % HMSG_M1_BASE) (by decide : 0 < HMSG_POS_ODD)
              have hpo : HMSG_POS_ODD = 12493 := rfl
              omega
            rw [bv_or_shift_eq_add_nat (Nat.mod_lt _ (by decide)) (by decide) (by omega)]
            congr 1; unfold mkGoodDigestOfAns hMsgRem54; dsimp only; rw [← hmsg_posHi_div961]; rfl
          have hu5_13 : u5.getReg .x13 = BitVec.ofNat 64 (mkGoodDigestOfAns hAns).lf2.val := by
            simp only [hu5, SymState.toState_getReg, chmSym4.res, RegFile.get, E.eval, BinOp.eval,
              hu4_5, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero, hmem4, hw0',
              show (511#64 : Word) = BitVec.ofNat 64 (2 ^ 9 - 1) from rfl,
              show (10#64 : Word).toNat % 64 = 10 from rfl]
            rw [bv_shr_and_mask_eq (hMsgW0 hAns) 10 9 (by decide) (by decide)]; rfl
          refine ⟨u5.setPC (u5.getReg .x1 &&& ~~~1#64), 36, 57, by omega, by omega,
            Steps.of_eq (hst0.trans (hst1.trans (hst2.trans (hst3.trans (hst4.trans hret)))))
              (by simp [chmSym0.res, chmSym1.res, chmSym2.res, chmSym3.res, chmSym4.res])
              (by simp [chmSym0.res, chmSym1.res, chmSym2.res, chmSym3.res, chmSym4.res]),
            by change u5.getReg .x1 &&& ~~~1#64 = _; rw [hregAll .x1 (by decide)],
            by rw [if_pos hcond]; refine ⟨?_, ?_, ?_, ?_⟩
               · rw [MachineState.getReg_setPC]; simp [hu5, chmSym4.res, RegFile.get, E.eval]
               · rw [MachineState.getReg_setPC]; exact hu5_11
               · rw [MachineState.getReg_setPC]; exact hu5_12
               · rw [MachineState.getReg_setPC]; exact hu5_13,
            fun r hr => by rw [MachineState.getReg_setPC]; exact hregAll r hr,
            fun a => by rw [MachineState.getMem_setPC]; exact hmem5 a⟩
        · have hnot : ¬ hMsgCond hAns := fun hc => h4 hc.2.2.2
          have hu4pc : u4.pc = base + BitVec.ofNat 64 (4 * 36) := by
            simp only [hu4, SymState.toState_pc, chmSym3.res, E.eval, BinOp.eval, CmpOp.eval,
              hu3_6, hu3_14, hu3_15, show signExtend12 16#12 = 16#64 from rfl,
              show signExtend12 24#12 = 24#64 from rfl, show signExtend12 32#12 = 32#64 from rfl,
              show signExtend12 40#12 = 40#64 from rfl, hmem3, hro_c2', hro_c3', hro_c4', hro_c5',
              hG_eq, hc4_cmp, decide_eq_true (by omega : HMSG_GATE_LIM ≤ hMsgGateVal hAns), ↓reduceIte]
            exact bv_reloc_off base _ _ _ rfl
          obtain ⟨t, hstF, htpc, ht10, hregF, hmemF⟩ := chmFail_spec hcode u4 hu4pc
          refine ⟨t, 22, 31, by omega, by omega,
            Steps.of_eq (hst0.trans (hst1.trans (hst2.trans (hst3.trans hstF))))
              (by simp [chmSym0.res, chmSym1.res, chmSym2.res, chmSym3.res])
              (by simp [chmSym0.res, chmSym1.res, chmSym2.res, chmSym3.res]),
            by rw [htpc, hreg_s4 .x1 (by decide)],
            by rw [if_neg hnot]; exact ht10,
            hreg_s4.trans (hregF.mono (by decide)) (fun _ h => h) (fun _ h => h),
            fun a => (hmemF a).trans (hmem4 a)⟩
      · have hnot : ¬ hMsgCond hAns := fun hc => h3 hc.2.2.1
        have hu3pc : u3.pc = base + BitVec.ofNat 64 (4 * 36) := by
          simp only [hu3, SymState.toState_pc, chmSym2.res, E.eval, BinOp.eval, CmpOp.eval,
            hu2_5, hu2_28, show signExtend12 24#12 = 24#64 from rfl, hmem2, hw3', hc3_cmp,
            decide_eq_true (by omega : HMSG_M2_LIM ≤ (hMsgW3 hAns).toNat), ↓reduceIte]
          exact bv_reloc_off base _ _ _ rfl
        obtain ⟨t, hstF, htpc, ht10, hregF, hmemF⟩ := chmFail_spec hcode u3 hu3pc
        refine ⟨t, 13, 13, by omega, by omega,
          Steps.of_eq (hst0.trans (hst1.trans (hst2.trans hstF)))
            (by simp [chmSym0.res, chmSym1.res, chmSym2.res])
            (by simp [chmSym0.res, chmSym1.res, chmSym2.res]),
          by rw [htpc, hreg_s3 .x1 (by decide)],
          by rw [if_neg hnot]; exact ht10,
          (hreg_s3.mono (by decide)).trans (hregF.mono (by decide)) (fun _ h => h) (fun _ h => h),
          fun a => (hmemF a).trans (hmem3 a)⟩
    · have hnot : ¬ hMsgCond hAns := fun hc => h2 hc.2.1
      have hu2pc : u2.pc = base + BitVec.ofNat 64 (4 * 36) := by
        simp only [hu2, SymState.toState_pc, chmSym1.res, E.eval, BinOp.eval, CmpOp.eval,
          hu1_5, hu1_6, show signExtend12 16#12 = 16#64 from rfl,
          show signExtend12 8#12 = 8#64 from rfl, hmem1, hw2', hro_c1', hc2_cmp,
          decide_eq_true (by omega : HMSG_M2_LIM ≤ (hMsgW2 hAns).toNat), ↓reduceIte]
        exact bv_reloc_off base _ _ _ rfl
      obtain ⟨t, hstF, htpc, ht10, hregF, hmemF⟩ := chmFail_spec hcode u2 hu2pc
      refine ⟨t, 11, 11, by omega, by omega,
        Steps.of_eq (hst0.trans (hst1.trans hstF))
          (by simp [chmSym0.res, chmSym1.res]) (by simp [chmSym0.res, chmSym1.res]),
        by rw [htpc, hreg_s2 .x1 (by decide)],
        by rw [if_neg hnot]; exact ht10,
        (hreg_s2.mono (by decide)).trans (hregF.mono (by decide)) (fun _ h => h) (fun _ h => h),
        fun a => (hmemF a).trans (hmem2 a)⟩
  · have hnot : ¬ hMsgCond hAns := fun hc => h1 hc.1
    have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 36) := by
      simp only [hu1, SymState.toState_pc, chmSym0.res, E.eval, BinOp.eval, CmpOp.eval,
        h4168, hro0_lit, show (10#64 : Word).toNat % 64 = 10 from rfl, hrem54_eq, hc1_cmp,
        decide_eq_true (by omega : HMSG_M1_LIM ≤ hMsgRem54 hAns), ↓reduceIte]
      exact bv_reloc_eq base _ _ rfl
    obtain ⟨t, hstF, htpc, ht10, hregF, hmemF⟩ := chmFail_spec hcode u1 hu1pc
    refine ⟨t, 8, 8, by omega, by omega,
      Steps.of_eq (hst0.trans hstF) (by simp [chmSym0.res]) (by simp [chmSym0.res]),
      by rw [htpc, hreg1 .x1 (by decide)],
      by rw [if_neg hnot]; exact ht10,
      (hreg1.mono (by decide)).trans (hregF.mono (by decide)) (fun _ h => h) (fun _ h => h),
      fun a => (hmemF a).trans (hmem1 a)⟩

end ShrincsGolfCandidate.M167_2832.Machine.VfCheckHMsgProof
