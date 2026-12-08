import ShrincsGolfCandidate.M167_2832.Machine.VfCommonHelpers

/-!
# `M167_2832` `H_msg` Gate Check Proof (`VfCheckHMsgProof.lean`)

Proves `checkHMsg_spec` (`CODE_check_hmsg`, 24 insns, `≤ 60` cyc, zero memory writes):
exact match to `hMsgCond hAns`, returning `a0 = 1`, `a1 = hMsgGateVal hAns % HMSG_T_MSG` on pass,
and `a0 = 0` on fail. (The verifier reads the leaf indices from the words `decode_hmsg_fields` stores.)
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

private theorem hmsg_gate_no_ovf {rem58 w2 : Nat}
    (h1 : rem58 < HMSG_M1_LIM) (h2 : w2 < HMSG_M2_LIM) :
    (rem58 / HMSG_M1_BASE) * HMSG_Q2 < 2 ^ 64 ∧
    (rem58 / HMSG_M1_BASE) * HMSG_Q2 + w2 / HMSG_NM5 < 2 ^ 64 := by
  have h1' : rem58 < HMSG_Q1 * HMSG_M1_BASE := h1
  have h2' : w2 < HMSG_Q2 * HMSG_NM5 := h2
  have hq1 : rem58 / HMSG_M1_BASE < HMSG_Q1 := by
    rw [Nat.mul_comm] at h1'
    exact (Nat.div_lt_iff_lt_mul (by decide : 0 < HMSG_M1_BASE)).mpr h1'
  have hq2 : w2 / HMSG_NM5 < HMSG_Q2 := by
    rw [Nat.mul_comm] at h2'
    exact (Nat.div_lt_iff_lt_mul (by decide : 0 < HMSG_NM5)).mpr h2'
  have hprod : HMSG_Q1 * HMSG_Q2 < 2 ^ 64 := by decide
  have hmul : (rem58 / HMSG_M1_BASE + 1) * HMSG_Q2 ≤ HMSG_Q1 * HMSG_Q2 :=
    Nat.mul_le_mul_right _ hq1
  rw [Nat.add_mul, Nat.one_mul] at hmul
  omega

private theorem hmsg_posHi_div961 (v1 : Nat) :
    (v1 % HMSG_POS_ODD) / 900 = ((v1 % HMSG_POS_ODD) / (30 * 30)) % 211 := by
  set p := v1 % HMSG_POS_ODD
  have hlt : p < 189900 := Nat.mod_lt _ (by decide)
  rw [show 30 * 30 = 900 from rfl, Nat.mod_eq_of_lt (by omega)]

/-! ### Symbolic Blocks for `CODE_check_hmsg` (`0x13fc`, 24 insns) -/

private def chmB0 : List (BitVec 32) := sliceCode CODE_check_hmsg 0 8
private def chmB1 : List (BitVec 32) := sliceCode CODE_check_hmsg 8 1
private def chmB3 : List (BitVec 32) := sliceCode CODE_check_hmsg 9 9
private def chmB4 : List (BitVec 32) := sliceCode CODE_check_hmsg 18 3
private def chmFail : List (BitVec 32) := sliceCode CODE_check_hmsg 22 1

shrincs_block chmSym0    := symRun {} chmB0   0x1000#64 12
shrincs_block chmSym1    := symRun {} chmB1   0x1000#64 6
shrincs_block chmSym3    := symRun {} chmB3   0x1000#64 12
shrincs_block chmSym4    := symRun {} chmB4   0x1000#64 20
shrincs_block chmSymFail := symRun {} chmFail 0x1000#64 4

private theorem chmIndep0    : allPcIndep chmB0   = true := rfl
private theorem chmIndep1    : allPcIndep chmB1   = true := rfl
private theorem chmIndep3    : allPcIndep chmB3   = true := rfl
private theorem chmIndep4    : allPcIndep chmB4   = true := rfl
private theorem chmIndepFail : allPcIndep chmFail = true := rfl

private theorem chmMem0    : chmSym0.res.st.mem    = [] := rfl
private theorem chmMem1    : chmSym1.res.st.mem    = [] := rfl
private theorem chmMem3    : chmSym3.res.st.mem    = [] := rfl
private theorem chmMem4    : chmSym4.res.st.mem    = [] := rfl
private theorem chmMemFail : chmSymFail.res.st.mem = [] := rfl

private theorem chmFail_spec {image : Image} {base : Word}
    (hcode : CodeAt image base CODE_check_hmsg)
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * 22)) :
    ∃ t : MachineState,
      Steps image s 2 2 t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x10 = 0#64 ∧
      RegsPreserved [.x10] s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have hsub : CodeAt image (base + BitVec.ofNat 64 (4 * 22)) chmFail := by
    simpa [chmFail] using CodeAt.sub hcode 22 1 (by decide)
  have hst := symRun_reloc chmSymFail chmIndepFail hsub s hpc
    (by simp [Result.obligs, chmSymFail.res, Oblig.all])
  set u1 := chmSymFail.res.st.toState s _ with hu1
  have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 23) := by
    simp only [hu1, SymState.toState_pc, chmSymFail.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
  have hret := Steps.of_ret hcode 23 rfl u1 hu1pc
  have hreg1 : RegsPreserved [.x10] s u1 := SymState.regsPreserved (by decide) s _
  have hmem1 : ∀ a, u1.getMem a = s.getMem a := SymState.memEq_of_nil chmMemFail s _
  refine ⟨u1.setPC (u1.getReg .x1 &&& ~~~1#64),
    Steps.of_eq (hst.trans hret) (by simp [chmSymFail.res]) (by simp [chmSymFail.res]),
    by change u1.getReg .x1 &&& ~~~1#64 = _; rw [hreg1 .x1 (by decide)],
    by rw [MachineState.getReg_setPC]; simp [hu1, chmSymFail.res, RegFile.get, E.eval],
    fun r hr => by rw [MachineState.getReg_setPC]; exact hreg1 r hr,
    fun a => by rw [MachineState.getMem_setPC]; exact hmem1 a⟩

/-- Complete specification of `CODE_check_hmsg` (`0x13fc`, 24 insns).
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
        t.getReg .x11 = BitVec.ofNat 64 (hMsgGateVal hAns % HMSG_T_MSG)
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
  have hrem58_eq : (hMsgW1 hAns) >>> 6 = BitVec.ofNat 64 (hMsgRem58 hAns) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, bv_ofNat_toNat_of_lt]
    · rfl
    · have := (hMsgW1 hAns).isLt; unfold hMsgRem58; omega
  have hrem58_lt64 : hMsgRem58 hAns < 2 ^ 64 := by
    have := (hMsgW1 hAns).isLt; unfold hMsgRem58; omega
  -- `[0..7]` chmB0
  have hsub0 : CodeAt image base chmB0 := by simpa [chmB0, sliceCode] using CodeAt.sub hcode 0 8 (by decide)
  have hobl0 : chmSym0.res.obligs s := by
    simp [Result.obligs, chmSym0.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval]
  have hst0 := symRun_reloc chmSym0 chmIndep0 hsub0 s hpc hobl0
  set u1 := chmSym0.res.st.toState s _ with hu1
  have hmem1 : ∀ a, u1.getMem a = s.getMem a := SymState.memEq_of_nil chmMem0 s _
  have hreg1 : RegsPreserved [.x5, .x6, .x7, .x14] s u1 := SymState.regsPreserved (by decide) s _
  have h4168 : s.getMem 4168#64 = hMsgW1 hAns := hw1
  have hro0_lit : s.getMem 16775424#64 = BitVec.ofNat 64 HMSG_M1_LIM := hro_c0
  have hu1_5 : u1.getReg .x5 = ADDR_HOUT := by
    simp only [hu1, SymState.toState_getReg, chmSym0.res, RegFile.get, E.eval, BinOp.eval]
  have hu1_6 : u1.getReg .x6 = DATA_BASE + RO_HMSG_CONSTS := by
    simp only [hu1, SymState.toState_getReg, chmSym0.res, RegFile.get, E.eval, BinOp.eval]; rfl
  have hu1_14 : u1.getReg .x14 = BitVec.ofNat 64 (hMsgRem58 hAns) := by
    simp only [hu1, SymState.toState_getReg, chmSym0.res, RegFile.get, E.eval, BinOp.eval,
      h4168, show (6#64 : Word).toNat % 64 = 6 from rfl, hrem58_eq]
  have hc1_cmp : (!(BitVec.ofNat 64 (hMsgRem58 hAns)).ult (BitVec.ofNat 64 HMSG_M1_LIM)) =
      decide (HMSG_M1_LIM ≤ hMsgRem58 hAns) := by
    rw [bv_uge_eq, bv_ofNat_toNat_of_lt (by decide), bv_ofNat_toNat_of_lt hrem58_lt64]
  by_cases h1 : hMsgRem58 hAns < HMSG_M1_LIM
  · -- Condition 1 holds: `[8..10]` chmB1
    have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 8) := by
      simp only [hu1, SymState.toState_pc, chmSym0.res, E.eval, BinOp.eval, CmpOp.eval,
        h4168, hro0_lit, show (6#64 : Word).toNat % 64 = 6 from rfl, hrem58_eq, hc1_cmp,
        decide_eq_false (by omega : ¬ HMSG_M1_LIM ≤ hMsgRem58 hAns), Bool.false_eq_true, ↓reduceIte]
      exact bv_reloc_eq base _ _ rfl
    have hsub1 : CodeAt image (base + BitVec.ofNat 64 (4 * 8)) chmB1 := by
      simpa [chmB1] using CodeAt.sub hcode 8 1 (by decide)
    have hobl1 : chmSym1.res.obligs u1 := by
      simp only [Result.obligs, chmSym1.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
        hu1_5, hu1_6, and_true]
      exact accessValid_hout 16 (by simp)
    have hst1 := symRun_reloc chmSym1 chmIndep1 hsub1 u1 hu1pc hobl1
    set u2 := chmSym1.res.st.toState u1 _ with hu2
    have hmem2 : ∀ a, u2.getMem a = s.getMem a := fun a => by rw [SymState.memEq_of_nil chmMem1, hmem1]
    have hreg2 : RegsPreserved [.x15] u1 u2 := SymState.regsPreserved (by decide) u1 _
    have hreg_s2 : RegsPreserved [.x5, .x6, .x7, .x14, .x15, .x28] s u2 :=
      (hreg1.mono (by decide)).trans (hreg2.mono (by decide)) (fun _ h => h) (fun _ h => h)
    have hu2_5 : u2.getReg .x5 = ADDR_HOUT := by rw [hreg2 .x5 (by decide), hu1_5]
    have hu2_6 : u2.getReg .x6 = DATA_BASE + RO_HMSG_CONSTS := by rw [hreg2 .x6 (by decide), hu1_6]
    have hu2_14 : u2.getReg .x14 = BitVec.ofNat 64 (hMsgRem58 hAns) := by rw [hreg2 .x14 (by decide), hu1_14]
    have hu2_15 : u2.getReg .x15 = hMsgW2 hAns := by
      simp only [hu2, SymState.toState_getReg, chmSym1.res, RegFile.get, E.eval, BinOp.eval,
        hu1_5, show signExtend12 16#12 = 16#64 from rfl, hmem1, hw2]
    have h2 : (hMsgW2 hAns).toNat < HMSG_M2_LIM := (hMsgW2 hAns).isLt
    -- Conditions 2 and 3 always hold (`HMSG_M2_LIM = 2^64`); the loads were dead and are gone.
    have hu2pc : u2.pc = base + BitVec.ofNat 64 (4 * 9) := by
      simp only [hu2, SymState.toState_pc, chmSym1.res, E.eval]
      exact bv_reloc_off base _ _ _ rfl
    set u3 := u2 with hu3
    have hreg_s3 : RegsPreserved [.x5, .x6, .x7, .x14, .x15, .x16, .x28] s u3 :=
      hreg_s2.mono (by decide)
    have hmem3 : ∀ a, u3.getMem a = s.getMem a := hmem2
    have hu3_5 : u3.getReg .x5 = ADDR_HOUT := hu2_5
    have hu3_6 : u3.getReg .x6 = DATA_BASE + RO_HMSG_CONSTS := hu2_6
    have hu3_14 : u3.getReg .x14 = BitVec.ofNat 64 (hMsgRem58 hAns) := hu2_14
    have hu3_15 : u3.getReg .x15 = hMsgW2 hAns := hu2_15
    have h3 : (hMsgW3 hAns).toNat < HMSG_M2_LIM := (hMsgW3 hAns).isLt
    -- `[9..17]` chmB3
    have hu3pc : u3.pc = base + BitVec.ofNat 64 (4 * 9) := hu2pc
    have hsub3 : CodeAt image (base + BitVec.ofNat 64 (4 * 9)) chmB3 := by
      simpa [chmB3] using CodeAt.sub hcode 9 9 (by decide)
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
    have hdiv1 : rv64_divu (BitVec.ofNat 64 (hMsgRem58 hAns)) (BitVec.ofNat 64 HMSG_M1_BASE) =
        BitVec.ofNat 64 (hMsgRem58 hAns / HMSG_M1_BASE) :=
      rv64_divu_ofNat _ _ hrem58_lt64 (by decide) (by decide)
    have hdiv2 : rv64_divu (hMsgW2 hAns) (BitVec.ofNat 64 HMSG_NM5) =
        BitVec.ofNat 64 ((hMsgW2 hAns).toNat / HMSG_NM5) := by
      have h := rv64_divu_ofNat (hMsgW2 hAns).toNat HMSG_NM5 (hMsgW2 hAns).isLt (by decide) (by decide)
      simpa [BitVec.ofNat_toNat] using h
    have hG_eq : rv64_divu (BitVec.ofNat 64 (hMsgRem58 hAns)) (BitVec.ofNat 64 HMSG_M1_BASE) *
        BitVec.ofNat 64 HMSG_Q2 + rv64_divu (hMsgW2 hAns) (BitVec.ofNat 64 HMSG_NM5) =
        BitVec.ofNat 64 (hMsgGateVal hAns) := by
      rw [hdiv1, hdiv2, bv_ofNat_mul, bv_ofNat_add]; rfl
    have hu4_30 : u4.getReg .x30 = BitVec.ofNat 64 (hMsgGateVal hAns) := by
      simp only [hu4, SymState.toState_getReg, chmSym3.res, RegFile.get, E.eval, BinOp.eval,
        hu3_6, hu3_14, hu3_15, show signExtend12 16#12 = 16#64 from rfl,
        show signExtend12 24#12 = 24#64 from rfl, show signExtend12 32#12 = 32#64 from rfl,
        hmem3, hro_c2, hro_c3, hro_c4, hG_eq]
    have hu4_5 : u4.getReg .x5 = ADDR_HOUT := by rw [hreg4 .x5 (by decide), hu3_5]
    have hu4_6 : u4.getReg .x6 = DATA_BASE + RO_HMSG_CONSTS := by rw [hreg4 .x6 (by decide), hu3_6]
    have hu4_14 : u4.getReg .x14 = BitVec.ofNat 64 (hMsgRem58 hAns) := by rw [hreg4 .x14 (by decide), hu3_14]
    have hu4_29 : u4.getReg .x29 = BitVec.ofNat 64 HMSG_M1_BASE := by
      simp only [hu4, SymState.toState_getReg, chmSym3.res, RegFile.get, E.eval, BinOp.eval,
        hu3_6, show signExtend12 16#12 = 16#64 from rfl, hmem3, hro_c2]
    have hc4_cmp : (!(BitVec.ofNat 64 (hMsgGateVal hAns)).ult (BitVec.ofNat 64 HMSG_GATE_LIM)) =
        decide (HMSG_GATE_LIM ≤ hMsgGateVal hAns) := by
      rw [bv_uge_eq, bv_ofNat_toNat_of_lt (by decide),
        bv_ofNat_toNat_of_lt (show hMsgGateVal hAns < 2 ^ 64 from hgate_ovf.2)]
    by_cases h4 : hMsgGateVal hAns < HMSG_GATE_LIM
    · -- All 4 conditions hold: `[18..20]` chmB4 + `[21]` ret
      have hcond : hMsgCond hAns := ⟨h1, h2, h3, h4⟩
      have hu4pc : u4.pc = base + BitVec.ofNat 64 (4 * 18) := by
        simp only [hu4, SymState.toState_pc, chmSym3.res, E.eval, BinOp.eval, CmpOp.eval,
          hu3_6, hu3_14, hu3_15, show signExtend12 16#12 = 16#64 from rfl,
          show signExtend12 24#12 = 24#64 from rfl, show signExtend12 32#12 = 32#64 from rfl,
          show signExtend12 40#12 = 40#64 from rfl, hmem3, hro_c2, hro_c3, hro_c4, hro_c5,
          hG_eq, hc4_cmp, decide_eq_false (by omega : ¬ HMSG_GATE_LIM ≤ hMsgGateVal hAns),
          Bool.false_eq_true, ↓reduceIte]
        exact bv_reloc_off base _ _ _ rfl
      have hsub4 : CodeAt image (base + BitVec.ofNat 64 (4 * 18)) chmB4 := by
        simpa [chmB4] using CodeAt.sub hcode 18 3 (by decide)
      have hobl4 : chmSym4.res.obligs u4 := by
        simp only [Result.obligs, chmSym4.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
          hu4_5, hu4_6, and_true]
        exact accessValid_hmsg_ro 48 (by simp)
      have hst4 := symRun_reloc chmSym4 chmIndep4 hsub4 u4 hu4pc hobl4
      set u5 := chmSym4.res.st.toState u4 _ with hu5
      have hu5pc : u5.pc = base + BitVec.ofNat 64 (4 * 21) := by
        simp only [hu5, SymState.toState_pc, chmSym4.res, E.eval]; exact bv_reloc_off base _ _ _ rfl
      have hmem5 : ∀ a, u5.getMem a = s.getMem a := fun a => by rw [SymState.memEq_of_nil chmMem4, hmem4]
      have hreg5 : RegsPreserved hmsgClob u4 u5 := SymState.regsPreserved (by decide) u4 _
      have hregAll : RegsPreserved hmsgClob s u5 := hreg_s4.trans hreg5 (fun _ h => h) (fun _ h => h)
      have hret := Steps.of_ret hcode 21 rfl u5 hu5pc
      have hu5_11 : u5.getReg .x11 = BitVec.ofNat 64 (hMsgGateVal hAns % HMSG_T_MSG) := by
        simp only [hu5, SymState.toState_getReg, chmSym4.res, RegFile.get, E.eval, BinOp.eval,
          hu4_6, hu4_30, show signExtend12 48#12 = 48#64 from rfl, hmem4, hro_c6]
        exact rv64_remu_ofNat _ _ hgate_ovf.2 (by decide) (by decide)
      refine ⟨u5.setPC (u5.getReg .x1 &&& ~~~1#64), 22, 34, by omega, by omega,
        Steps.of_eq (hst0.trans (hst1.trans (hst3.trans (hst4.trans hret))))
          (by simp [chmSym0.res, chmSym1.res, chmSym3.res, chmSym4.res])
          (by simp [chmSym0.res, chmSym1.res, chmSym3.res, chmSym4.res]),
        by change u5.getReg .x1 &&& ~~~1#64 = _; rw [hregAll .x1 (by decide)],
        by rw [if_pos hcond]; refine ⟨?_, ?_⟩
           · rw [MachineState.getReg_setPC]; simp [hu5, chmSym4.res, RegFile.get, E.eval]
           · rw [MachineState.getReg_setPC]; exact hu5_11,
        fun r hr => by rw [MachineState.getReg_setPC]; exact hregAll r hr,
        fun a => by rw [MachineState.getMem_setPC]; exact hmem5 a⟩
    · have hnot : ¬ hMsgCond hAns := fun hc => h4 hc.2.2.2
      have hu4pc : u4.pc = base + BitVec.ofNat 64 (4 * 22) := by
        simp only [hu4, SymState.toState_pc, chmSym3.res, E.eval, BinOp.eval, CmpOp.eval,
          hu3_6, hu3_14, hu3_15, show signExtend12 16#12 = 16#64 from rfl,
          show signExtend12 24#12 = 24#64 from rfl, show signExtend12 32#12 = 32#64 from rfl,
          show signExtend12 40#12 = 40#64 from rfl, hmem3, hro_c2, hro_c3, hro_c4, hro_c5,
          hG_eq, hc4_cmp, decide_eq_true (by omega : HMSG_GATE_LIM ≤ hMsgGateVal hAns), ↓reduceIte]
        exact bv_reloc_off base _ _ _ rfl
      obtain ⟨t, hstF, htpc, ht10, hregF, hmemF⟩ := chmFail_spec hcode u4 hu4pc
      refine ⟨t, 20, 29, by omega, by omega,
        Steps.of_eq (hst0.trans (hst1.trans (hst3.trans hstF)))
          (by simp [chmSym0.res, chmSym1.res, chmSym3.res])
          (by simp [chmSym0.res, chmSym1.res, chmSym3.res]),
        by rw [htpc, hreg_s4 .x1 (by decide)],
        by rw [if_neg hnot]; exact ht10,
        hreg_s4.trans (hregF.mono (by decide)) (fun _ h => h) (fun _ h => h),
        fun a => (hmemF a).trans (hmem4 a)⟩
  · have hnot : ¬ hMsgCond hAns := fun hc => h1 hc.1
    have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 22) := by
      simp only [hu1, SymState.toState_pc, chmSym0.res, E.eval, BinOp.eval, CmpOp.eval,
        h4168, hro0_lit, show (6#64 : Word).toNat % 64 = 6 from rfl, hrem58_eq, hc1_cmp,
        decide_eq_true (by omega : HMSG_M1_LIM ≤ hMsgRem58 hAns), ↓reduceIte]
      exact bv_reloc_eq base _ _ rfl
    obtain ⟨t, hstF, htpc, ht10, hregF, hmemF⟩ := chmFail_spec hcode u1 hu1pc
    refine ⟨t, 10, 10, by omega, by omega,
      Steps.of_eq (hst0.trans hstF) (by simp [chmSym0.res]) (by simp [chmSym0.res]),
      by rw [htpc, hreg1 .x1 (by decide)],
      by rw [if_neg hnot]; exact ht10,
      (hreg1.mono (by decide)).trans (hregF.mono (by decide)) (fun _ h => h) (fun _ h => h),
      fun a => (hmemF a).trans (hmem1 a)⟩

end ShrincsGolfCandidate.M167_2832.Machine.VfCheckHMsgProof
