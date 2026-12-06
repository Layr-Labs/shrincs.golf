import ShrincsGolfCandidate.Cubic3S.Machine.RoDataOps
import ShrincsGolfCandidate.Cubic3S.Machine.DecodeWotsPure
import ShrincsGolfCandidate.Cubic3S.Machine.DecodeWotsBlocks
import ShrincsGolfCandidate.Cubic3S.Machine.DecodeWotsLoop

/-!
# `Cubic3S` `decode_wots` Refinement (`DecodeWots.lean`)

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

/-! ============================================================================
    SECTION 4: Full `decodeWots_spec` (loops in `DecodeWotsLoop`, blocks in `DecodeWotsBlocks`)
    ============================================================================ -/

theorem decodeWots_spec {image : Image} {base : Word}
    (hcode : CodeAt image base decodeWotsCode) (s : MachineState) (hpc : s.pc = base)
    (hro : RoDataAt s) (l : Nat) (hl : l < D_LAYERS) (ans : BitVec 256)
    (ha0 : s.getReg .x10 = BitVec.ofNat 64 l) (hhout : HoutAt s ans) :
    ∃ t : MachineState, ∃ st cyc,
      st ≤ 440 ∧ cyc ≤ 22 * htL l + 59 ∧
      Steps image s st cyc t ∧
      t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x10 = (if (decodeHWots l ans).isSome then 1#64 else 0#64) ∧
      (∀ d, decodeHWots l ans = some d →
        DigitsAt t l d ∧ t.getMem (ADDR_CTRS + 32#64) = BitVec.ofNat 64 (wotsStep1Idx l d)) ∧
      RegsPreserved decodeWotsClob s t ∧
      MemEqOutside [(0x1300, 0x1320), (0x1360, 0x1368)] s t := by
  have hcb := htCnt_bounds l hl
  have hrp := ro_htParams ⟨l, hl⟩
  set htAddr := (BitVec.ofNat 64 l <<< 6) + 0xffff00#64 with hhtAddr
  have hroMem : ∀ off, off + 8 ≤ 64 → off % 8 = 0 →
      s.getMem (htAddr + BitVec.ofNat 64 off) = roU64 (400 + 64 * l + off) := by
    intro off hoff hal
    rw [hhtAddr, htParamAddr_eq l hl off (by omega)]
    exact roData_getMem hro (400 + 64 * l + off) (by omega) (by unfold D_LAYERS RODATA_LEN at *; omega)
  -- Helper for `dw_fail` (`off 59..60`)
  have hfail : ∀ (u : MachineState) (st0 cyc0 : Nat),
      st0 ≤ 430 → cyc0 ≤ 22 * htL l + 57 →
      Steps image s st0 cyc0 u →
      u.pc = base + BitVec.ofNat 64 (4 * 59) →
      RegsPreserved decodeWotsClob s u →
      MemEqOutside [(0x1300, 0x1320), (0x1360, 0x1368)] s u →
      decodeHWots l ans = none →
      ∃ t : MachineState, ∃ st cyc,
        st ≤ 440 ∧ cyc ≤ 22 * htL l + 59 ∧ Steps image s st cyc t ∧
        t.pc = s.getReg .x1 &&& ~~~1#64 ∧
        t.getReg .x10 = (if (decodeHWots l ans).isSome then 1#64 else 0#64) ∧
        (∀ d, decodeHWots l ans = some d →
          DigitsAt t l d ∧ t.getMem (ADDR_CTRS + 32#64) = BitVec.ofNat 64 (wotsStep1Idx l d)) ∧
        RegsPreserved decodeWotsClob s t ∧
        MemEqOutside [(0x1300, 0x1320), (0x1360, 0x1368)] s t := by
    intro u st0 cyc0 hst0Le hcyc0Le hstU hupc hregsU hmemU hnone
    have hsubF : CodeAt image (base + BitVec.ofNat 64 (4 * 59)) dwFail := dwFail_at hcode
    have hstF := symRun_reloc dwSymFail dwIndepFail hsubF u hupc trivial
    set v := dwSymFail.res.st.toState u (dwSymFail.res.pc.eval u + (base + BitVec.ofNat 64 (4 * 59) - 0x1000#64)) with hv
    have hvpc : v.pc = base + BitVec.ofNat 64 (4 * 60) := by
      simp only [hv, SymState.toState_pc, dwSymFail.res, E.eval]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 59)) (BitVec.ofNat 64 (4 * 1))
    have hret := Steps.of_ret hcode 60 dwIdx60 v hvpc
    have hregsAll : RegsPreserved decodeWotsClob s v :=
      hregsU.trans (SymState.regsPreserved dwPresFail u _) (fun _ h => h) (fun _ h => h)
    have hstF_eq : dwSymFail.res.steps = 1 ∧ dwSymFail.res.cycles = 1 := ⟨rfl, rfl⟩
    refine ⟨v.setPC (v.getReg .x1 &&& ~~~1#64), st0 + 2, cyc0 + 2, by omega, by omega,
      Steps.of_eq ((hstU.trans hstF).trans hret) (by omega) (by omega),
      (by change v.getReg .x1 &&& ~~~1#64 = _; rw [hregsAll .x1 (by decide)]),
      (by rw [hnone]; simp [MachineState.getReg_setPC, hv, dwSymFail.res, RegFile.get, E.eval]),
      (fun d hd => by rw [hnone] at hd; cases hd),
      (fun r hr => by rw [MachineState.getReg_setPC]; exact hregsAll r hr),
      (fun a ha => by rw [MachineState.getMem_setPC]; exact (SymState.memEq_of_nil dwNilFail u _ a).trans (hmemU a ha))⟩
  -- 1. Check `W3 < htTHit l` (`dwBlk0`)
  have hsub0 : CodeAt image base dwBlk0 := by have := dwBlk0_at hcode; simpa [dwBlk0] using this
  have hobl0 : dwSym0.res.obligs s := by
    simp only [Result.obligs, dwSym0.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
      ha0, show (6#64 : Word).toNat % 64 = 6 from rfl, htAddr24_eq l]
    exact htParamAddr_valid l hl 24 (by decide) (by decide)
  have hst0 := symRun_reloc dwSym0 dwIndep0 hsub0 s hpc hobl0
  set u0 := dwSym0.res.st.toState s (dwSym0.res.pc.eval s + (base - 0x1000#64)) with hu0
  have hregs0 : RegsPreserved decodeWotsClob s u0 := SymState.regsPreserved dwPres0 s _
  have hmem0 : ∀ a, u0.getMem a = s.getMem a := SymState.memEq_of_nil dwNil0 s _
  have hu0_5 : u0.getReg .x5 = htAddr := by
    simp only [hu0, SymState.toState_getReg, dwSym0.res, RegFile.get, E.eval, BinOp.eval, ha0,
      show (6#64 : Word).toNat % 64 = 6 from rfl, hhtAddr]
  have hu0_6 : u0.getReg .x6 = ADDR_HOUT := by
    simp only [hu0, SymState.toState_getReg, dwSym0.res, RegFile.get, E.eval, ADDR_HOUT]
  have hT_read : s.getMem (htAddr + 24#64) = BitVec.ofNat 64 (htTHit l) := by
    simpa [show (24#64 : Word) = BitVec.ofNat 64 0x18 from rfl] using (hroMem 0x18 (by decide) (by decide)).trans hrp.2.2.2.1
  by_cases hw3 : (ansWord ans 3).toNat < htTHit l
  swap
  · have hu0pc : u0.pc = base + BitVec.ofNat 64 (4 * 59) := by
      simp only [hu0, SymState.toState_pc, dwSym0.res, E.eval, CmpOp.eval, BinOp.eval,
        ha0, show (6#64 : Word).toNat % 64 = 6 from rfl, htAddr24_eq l, ← hhtAddr, hT_read,
        show (0x1218#64 : Word) = ADDR_HOUT + 24#64 from rfl, hhout.2.2.2]
      have hcmp : (!BitVec.ult (ansWord ans 3) (BitVec.ofNat 64 (htTHit l))) = true := by
        simp only [BitVec.ult, bv_ofNat_toNat_of_lt (htTHit_lt l hl), Bool.not_eq_true', decide_eq_false_iff_not]; omega
      simp only [hcmp, ↓reduceIte]
      exact bv_reloc_pc0 base (BitVec.ofNat 64 (4 * 59))
    exact hfail u0 9 9 (by decide) (by omega) (Steps.of_eq hst0 (by rfl) (by rfl)) hu0pc hregs0 (fun a _ => hmem0 a)
      (by unfold decodeHWots; simp [hw3])
  have hu0pc : u0.pc = base + BitVec.ofNat 64 (4 * 9) := by
    simp only [hu0, SymState.toState_pc, dwSym0.res, E.eval, CmpOp.eval, BinOp.eval,
      ha0, show (6#64 : Word).toNat % 64 = 6 from rfl, htAddr24_eq l, ← hhtAddr, hT_read,
      show (0x1218#64 : Word) = ADDR_HOUT + 24#64 from rfl, hhout.2.2.2]
    have hcmp : (!BitVec.ult (ansWord ans 3) (BitVec.ofNat 64 (htTHit l))) = false := by
      simp only [BitVec.ult, bv_ofNat_toNat_of_lt (htTHit_lt l hl), Bool.not_eq_false', decide_eq_true_eq]; omega
    simp only [hcmp, Bool.false_eq_true, ↓reduceIte]
    exact bv_reloc_pc0 base (BitVec.ofNat 64 (4 * 9))
  -- 2. Check `W0 < htWordLim l 0` (`dwBlk1`)
  have hsub1 : CodeAt image (base + BitVec.ofNat 64 (4 * 9)) dwBlk1 := dwBlk1_at hcode
  have hobl1 : dwSym1.res.obligs u0 := by
    simp only [Result.obligs, dwSym1.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hu0_5, hu0_6]
    refine ⟨by simpa [BitVec.add_zero] using htParamAddr_valid l hl 0 (by decide) (by decide),
      accessValid_of_nat _ 8 (by simp [ADDR_HOUT, MEMORY_BYTES]) (by decide)⟩
  have hst1 := symRun_reloc dwSym1 dwIndep1 hsub1 u0 hu0pc hobl1
  set u1 := dwSym1.res.st.toState u0 (dwSym1.res.pc.eval u0 + (base + BitVec.ofNat 64 (4 * 9) - 0x1000#64)) with hu1
  have hregs1 : RegsPreserved decodeWotsClob s u1 := hregs0.trans (SymState.regsPreserved dwPres1 u0 _) (fun _ h => h) (fun _ h => h)
  have hmem1 : ∀ a, u1.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil dwNil1 u0 _ a).trans (hmem0 a)
  have hu1_5 : u1.getReg .x5 = htAddr := by simp only [hu1, SymState.toState_getReg, dwSym1.res, RegFile.get, E.eval, hu0_5]
  have hu1_6 : u1.getReg .x6 = ADDR_HOUT := by simp only [hu1, SymState.toState_getReg, dwSym1.res, RegFile.get, E.eval, hu0_6]
  have hM0_read : u0.getMem htAddr = BitVec.ofNat 64 (htWordMax l 0) := by
    rw [hmem0]; simpa [BitVec.add_zero] using (hroMem 0 (by decide) (by decide)).trans hrp.1
  by_cases hw0 : (ansWord ans 0).toNat < htWordLim l 0
  swap
  · have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 59) := by
      simp only [hu1, SymState.toState_pc, dwSym1.res, E.eval, CmpOp.eval, Addr.eval, hu0_5, hu0_6, hM0_read, hmem0, hhout.1]
      have hcmp : BitVec.ult (BitVec.ofNat 64 (htWordMax l 0)) (ansWord ans 0) = true := by
        cases hc : BitVec.ult (BitVec.ofNat 64 (htWordMax l 0)) (ansWord ans 0)
        · exfalso; exact hw0 ((htWordMax_iff_lt l 0 hl (by decide) _).mp hc)
        · rfl
      simp only [hcmp, ↓reduceIte]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 9)) (BitVec.ofNat 64 (4 * 50))
    exact hfail u1 12 12 (by decide) (by omega) (Steps.of_eq (hst0.trans hst1) (by rfl) (by rfl)) hu1pc hregs1 (fun a _ => hmem1 a)
      (by unfold decodeHWots; simp [hw0])
  have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 12) := by
    simp only [hu1, SymState.toState_pc, dwSym1.res, E.eval, CmpOp.eval, Addr.eval, hu0_5, hu0_6, hM0_read, hmem0, hhout.1]
    rw [(htWordMax_iff_lt l 0 hl (by decide) _).mpr hw0]
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 9)) (BitVec.ofNat 64 (4 * 3))
  -- 3. Check `W1 < htWordLim l 1` (`dwBlk2`)
  have hsub2 : CodeAt image (base + BitVec.ofNat 64 (4 * 12)) dwBlk2 := dwBlk2_at hcode
  have hobl2 : dwSym2.res.obligs u1 := by
    simp only [Result.obligs, dwSym2.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hu1_5, hu1_6]
    refine ⟨htParamAddr_valid l hl 8 (by decide) (by decide),
      accessValid_of_nat _ 8 (by simp [ADDR_HOUT, MEMORY_BYTES]) (by decide)⟩
  have hst2 := symRun_reloc dwSym2 dwIndep2 hsub2 u1 hu1pc hobl2
  set u2 := dwSym2.res.st.toState u1 (dwSym2.res.pc.eval u1 + (base + BitVec.ofNat 64 (4 * 12) - 0x1000#64)) with hu2
  have hregs2 : RegsPreserved decodeWotsClob s u2 := hregs1.trans (SymState.regsPreserved dwPres2 u1 _) (fun _ h => h) (fun _ h => h)
  have hmem2 : ∀ a, u2.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil dwNil2 u1 _ a).trans (hmem1 a)
  have hu2_5 : u2.getReg .x5 = htAddr := by simp only [hu2, SymState.toState_getReg, dwSym2.res, RegFile.get, E.eval, hu1_5]
  have hu2_6 : u2.getReg .x6 = ADDR_HOUT := by simp only [hu2, SymState.toState_getReg, dwSym2.res, RegFile.get, E.eval, hu1_6]
  have hM1_read : u1.getMem (htAddr + 8#64) = BitVec.ofNat 64 (htWordMax l 1) := by
    rw [hmem1]; exact (hroMem 8 (by decide) (by decide)).trans hrp.2.1
  by_cases hw1 : (ansWord ans 1).toNat < htWordLim l 1
  swap
  · have hu2pc : u2.pc = base + BitVec.ofNat 64 (4 * 59) := by
      simp only [hu2, SymState.toState_pc, dwSym2.res, E.eval, CmpOp.eval, BinOp.eval, hu1_5, hu1_6, hM1_read, hmem1, hhout.2.1]
      have hcmp : BitVec.ult (BitVec.ofNat 64 (htWordMax l 1)) (ansWord ans 1) = true := by
        cases hc : BitVec.ult (BitVec.ofNat 64 (htWordMax l 1)) (ansWord ans 1)
        · exfalso; exact hw1 ((htWordMax_iff_lt l 1 hl (by decide) _).mp hc)
        · rfl
      simp only [hcmp, ↓reduceIte]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 12)) (BitVec.ofNat 64 (4 * 47))
    exact hfail u2 15 15 (by decide) (by omega) (Steps.of_eq ((hst0.trans hst1).trans hst2) (by rfl) (by rfl)) hu2pc hregs2 (fun a _ => hmem2 a)
      (by unfold decodeHWots; simp [hw1])
  have hu2pc : u2.pc = base + BitVec.ofNat 64 (4 * 15) := by
    simp only [hu2, SymState.toState_pc, dwSym2.res, E.eval, CmpOp.eval, BinOp.eval, hu1_5, hu1_6, hM1_read, hmem1, hhout.2.1]
    rw [(htWordMax_iff_lt l 1 hl (by decide) _).mpr hw1]
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 12)) (BitVec.ofNat 64 (4 * 3))
  -- 4. Check `W2 < htWordLim l 2` (`dwBlk3`)
  have hsub3 : CodeAt image (base + BitVec.ofNat 64 (4 * 15)) dwBlk3 := dwBlk3_at hcode
  have hobl3 : dwSym3.res.obligs u2 := by
    simp only [Result.obligs, dwSym3.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hu2_5, hu2_6]
    refine ⟨htParamAddr_valid l hl 16 (by decide) (by decide),
      accessValid_of_nat _ 8 (by simp [ADDR_HOUT, MEMORY_BYTES]) (by decide)⟩
  have hst3 := symRun_reloc dwSym3 dwIndep3 hsub3 u2 hu2pc hobl3
  set u3 := dwSym3.res.st.toState u2 (dwSym3.res.pc.eval u2 + (base + BitVec.ofNat 64 (4 * 15) - 0x1000#64)) with hu3
  have hregs3 : RegsPreserved decodeWotsClob s u3 := hregs2.trans (SymState.regsPreserved dwPres3 u2 _) (fun _ h => h) (fun _ h => h)
  have hmem3 : ∀ a, u3.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil dwNil3 u2 _ a).trans (hmem2 a)
  have hu3_5 : u3.getReg .x5 = htAddr := by simp only [hu3, SymState.toState_getReg, dwSym3.res, RegFile.get, E.eval, hu2_5]
  have hu3_6 : u3.getReg .x6 = ADDR_HOUT := by simp only [hu3, SymState.toState_getReg, dwSym3.res, RegFile.get, E.eval, hu2_6]
  have hM2_read : u2.getMem (htAddr + 16#64) = BitVec.ofNat 64 (htWordMax l 2) := by
    rw [hmem2]; exact (hroMem 16 (by decide) (by decide)).trans hrp.2.2.1
  by_cases hw2 : (ansWord ans 2).toNat < htWordLim l 2
  swap
  · have hu3pc : u3.pc = base + BitVec.ofNat 64 (4 * 59) := by
      simp only [hu3, SymState.toState_pc, dwSym3.res, E.eval, CmpOp.eval, BinOp.eval, hu2_5, hu2_6, hM2_read, hmem2, hhout.2.2.1]
      have hcmp : BitVec.ult (BitVec.ofNat 64 (htWordMax l 2)) (ansWord ans 2) = true := by
        cases hc : BitVec.ult (BitVec.ofNat 64 (htWordMax l 2)) (ansWord ans 2)
        · exfalso; exact hw2 ((htWordMax_iff_lt l 2 hl (by decide) _).mp hc)
        · rfl
      simp only [hcmp, ↓reduceIte]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 15)) (BitVec.ofNat 64 (4 * 44))
    exact hfail u3 18 18 (by decide) (by omega) (Steps.of_eq (((hst0.trans hst1).trans hst2).trans hst3) (by rfl) (by rfl)) hu3pc hregs3 (fun a _ => hmem3 a)
      (by unfold decodeHWots; simp [hw2])
  have hu3pc : u3.pc = base + BitVec.ofNat 64 (4 * 18) := by
    simp only [hu3, SymState.toState_pc, dwSym3.res, E.eval, CmpOp.eval, BinOp.eval, hu2_5, hu2_6, hM2_read, hmem2, hhout.2.2.1]
    rw [(htWordMax_iff_lt l 2 hl (by decide) _).mpr hw2]
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 15)) (BitVec.ofNat 64 (4 * 3))
  -- 5. Load `w_lo`, `l_hi`, `l` (`lbu` at `18, 19, 20`) + `dwBlkInit` (`[21..26)`)
  have hroByte : ∀ off < 64, accessValid (htAddr + BitVec.ofNat 64 off) 1 = true ∧
      s.getByte (htAddr + BitVec.ofNat 64 off) = roByte (400 + 64 * l + off) := fun off hoff => by
    rw [hhtAddr, htParamAddr_eq l hl off hoff]
    refine ⟨accessValid_of_nat _ 1 (by
      rw [roData_addr_toNat _ (by unfold D_LAYERS RODATA_LEN at *; omega)]
      simp only [RODATA_LO, MEMORY_BYTES]; unfold D_LAYERS at hl; omega) (Nat.mod_one _),
      roData_getByte hro _ (by unfold D_LAYERS RODATA_LEN at *; omega)⟩
  have hlbu1 := Steps.of_lbu (rd := .x11) (rs1 := .x5) (off := 0x2d#12)
    (by rw [dwFetch18 hcode u3 hu3pc]; rfl)
    (by rw [hu3_5, show signExtend12 0x2d#12 = BitVec.ofNat 64 0x2d from rfl]; exact (hroByte 0x2d (by decide)).1)
  set v1 := (u3.setReg .x11 ((u3.getByte (u3.getReg .x5 + signExtend12 0x2d#12)).zeroExtend 64)).setPC (u3.pc + 4#64) with hv1
  have hv1pc : v1.pc = base + BitVec.ofNat 64 (4 * 19) := by change u3.pc + 4#64 = _; rw [hu3pc, BitVec.add_assoc]; rfl
  have hv1_5 : v1.getReg .x5 = htAddr := by
    rw [hv1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hu3_5]
  have hlbu2 := Steps.of_lbu (rd := .x12) (rs1 := .x5) (off := 0x2e#12)
    (by rw [dwFetch19 hcode v1 hv1pc]; rfl)
    (by rw [hv1_5, show signExtend12 0x2e#12 = BitVec.ofNat 64 0x2e from rfl]; exact (hroByte 0x2e (by decide)).1)
  set v2 := (v1.setReg .x12 ((v1.getByte (v1.getReg .x5 + signExtend12 0x2e#12)).zeroExtend 64)).setPC (v1.pc + 4#64) with hv2
  have hv2pc : v2.pc = base + BitVec.ofNat 64 (4 * 20) := by change v1.pc + 4#64 = _; rw [hv1pc, BitVec.add_assoc]; rfl
  have hv2_5 : v2.getReg .x5 = htAddr := by
    rw [hv2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), hv1_5]
  have hlbu3 := Steps.of_lbu (rd := .x13) (rs1 := .x5) (off := 0x2c#12)
    (by rw [dwFetch20 hcode v2 hv2pc]; rfl)
    (by rw [hv2_5, show signExtend12 0x2c#12 = BitVec.ofNat 64 0x2c from rfl]; exact (hroByte 0x2c (by decide)).1)
  set v3 := (v2.setReg .x13 ((v2.getByte (v2.getReg .x5 + signExtend12 0x2c#12)).zeroExtend 64)).setPC (v2.pc + 4#64) with hv3
  have hv3pc : v3.pc = base + BitVec.ofNat 64 (4 * 21) := by change v2.pc + 4#64 = _; rw [hv2pc, BitVec.add_assoc]; rfl
  have hv3Mem : ∀ a, v3.getMem a = s.getMem a := fun a => by
    rw [hv3, MachineState.getMem_setPC, MachineState.getMem_setReg,
        hv2, MachineState.getMem_setPC, MachineState.getMem_setReg,
        hv1, MachineState.getMem_setPC, MachineState.getMem_setReg, hmem3 a]
  have hregsV3 : RegsPreserved decodeWotsClob s v3 := fun r hr => by
    have h11 : r ≠ .x11 := fun h => hr (by simp [decodeWotsClob, h])
    have h12 : r ≠ .x12 := fun h => hr (by simp [decodeWotsClob, h])
    have h13 : r ≠ .x13 := fun h => hr (by simp [decodeWotsClob, h])
    rw [hv3, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ h13.symm,
        hv2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ h12.symm,
        hv1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ h11.symm,
        hregs3 r hr]
  have hsubI : CodeAt image (base + BitVec.ofNat 64 (4 * 21)) dwBlkInit := dwBlkInit_at hcode
  have hstI := symRun_reloc dwSymInit dwIndepInit hsubI v3 hv3pc trivial
  set u4 := dwSymInit.res.st.toState v3 (dwSymInit.res.pc.eval v3 + (base + BitVec.ofNat 64 (4 * 21) - 0x1000#64)) with hu4
  have hu4pc : u4.pc = base + BitVec.ofNat 64 (4 * 26) := by
    simp only [hu4, SymState.toState_pc, dwSymInit.res, E.eval]
    exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 21)) (BitVec.ofNat 64 (4 * 5))
  have hregs4 : RegsPreserved decodeWotsClob s u4 :=
    hregsV3.trans (SymState.regsPreserved dwPresInit v3 _) (fun _ h => h) (fun _ h => h)
  have hmem4 : ∀ a, u4.getMem a = s.getMem a := fun a => (SymState.memEq_of_nil dwNilInit v3 _ a).trans (hv3Mem a)
  have hv1_reg : ∀ r : Reg, r ≠ .x11 → v1.getReg r = u3.getReg r := fun r hr => by
    rw [hv1, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hr.symm]
  have hv2_reg : ∀ r : Reg, r ≠ .x12 → v2.getReg r = v1.getReg r := fun r hr => by
    rw [hv2, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hr.symm]
  have hv3_reg : ∀ r : Reg, r ≠ .x13 → v3.getReg r = v2.getReg r := fun r hr => by
    rw [hv3, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ hr.symm]
  have hu4_5 : u4.getReg .x5 = htAddr := by
    simp only [hu4, SymState.toState_getReg, dwSymInit.res, RegFile.get, E.eval]
    rw [hv3_reg .x5 (by decide), hv2_5]
  have hu4_6 : u4.getReg .x6 = ADDR_HOUT := by
    simp only [hu4, SymState.toState_getReg, dwSymInit.res, RegFile.get, E.eval]
    rw [hv3_reg .x6 (by decide), hv2_reg .x6 (by decide), hv1_reg .x6 (by decide), hu3_6]
  have hu4_11 : u4.getReg .x11 = BitVec.ofNat 64 (htWLo l) := by
    simp only [hu4, SymState.toState_getReg, dwSymInit.res, RegFile.get, E.eval]
    rw [hv3_reg .x11 (by decide), hv2_reg .x11 (by decide), hv1, MachineState.getReg_setPC,
      MachineState.getReg_setReg_eq (by decide), hu3_5,
      show signExtend12 0x2d#12 = BitVec.ofNat 64 0x2d from rfl]
    have hb : u3.getByte (htAddr + BitVec.ofNat 64 0x2d) = roByte (400 + 64 * l + 0x2d) := by
      have : u3.getByte (htAddr + BitVec.ofNat 64 0x2d) = s.getByte (htAddr + BitVec.ofNat 64 0x2d) := by
        simp [MachineState.getByte, hmem3]
      rw [this]; exact (hroByte 0x2d (by decide)).2
    rw [hb, hrp.2.2.2.2.2.2.2.2.1]; apply BitVec.eq_of_toNat_eq
    dsimp only; rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  have hu4_12 : u4.getReg .x12 = BitVec.ofNat 64 (htLHi l) := by
    simp only [hu4, SymState.toState_getReg, dwSymInit.res, RegFile.get, E.eval]
    rw [hv3_reg .x12 (by decide), hv2, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide),
      hv1_5, show signExtend12 0x2e#12 = BitVec.ofNat 64 0x2e from rfl]
    have hb : v1.getByte (htAddr + BitVec.ofNat 64 0x2e) = roByte (400 + 64 * l + 0x2e) := by
      have : v1.getByte (htAddr + BitVec.ofNat 64 0x2e) = s.getByte (htAddr + BitVec.ofNat 64 0x2e) := by
        simp [MachineState.getByte, hv1, MachineState.getMem_setPC, MachineState.getMem_setReg, hmem3]
      rw [this]; exact (hroByte 0x2e (by decide)).2
    rw [hb, hrp.2.2.2.2.2.2.2.2.2.1]; apply BitVec.eq_of_toNat_eq
    dsimp only; rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  have hstPre : Steps image s 26 26 u4 :=
    Steps.of_eq (((((((hst0.trans hst1).trans hst2).trans hst3).trans hlbu1).trans hlbu2).trans hlbu3).trans hstI) (by rfl) (by rfl)
  -- 6. Three word iterations (`k = 0, 1, 2`)
  have hro4 : RoDataAt u4 := fun i hi => by simp [MachineState.getByte, hmem4]; exact hro i hi
  have hhout4 : HoutAt u4 ans := ⟨(hmem4 _).trans hhout.1, (hmem4 _).trans hhout.2.1,
    (hmem4 _).trans hhout.2.2.1, (hmem4 _).trans hhout.2.2.2⟩
  set ds0 := dwUnpack l (htCnt0 l) 0 (ansWord ans 0).toNat
  set ds1 := dwUnpack l (htCnt1 l) (htCnt0 l) (ansWord ans 1).toNat
  set ds2 := dwUnpack l (htCnt2 l) (htCnt0 l + htCnt1 l) (ansWord ans 2).toNat
  obtain ⟨w1, stW0, cycW0, hstW0Le, hcycW0Le, hstW0, hw1pc, hw1_5, hw1_6, hw1_11, hw1_12, hw1_14,
    hw1_15, hw1_16, hw1_17, hw1_31, hw1Dig, hw1Oth, hregsW0, hmemW0⟩ :=
    dw_word_iter hcode l 0 0 0 0 0 hl (by decide) ans u4 hro4 hhout4 hu4pc hu4_5 hu4_6 hu4_11 hu4_12
      (by simp only [hu4, SymState.toState_getReg, dwSymInit.res, RegFile.get, E.eval])
      (by simp only [hu4, SymState.toState_getReg, dwSymInit.res, RegFile.get, E.eval])
      (by simp only [hu4, SymState.toState_getReg, dwSymInit.res, RegFile.get, E.eval])
      (by simp only [hu4, SymState.toState_getReg, dwSymInit.res, RegFile.get, E.eval])
      (by simp only [hu4, SymState.toState_getReg, dwSymInit.res, RegFile.get, E.eval])
      (by simp; omega)
  have hroW1 : RoDataAt w1 := fun i hi => by
    have hmem : w1.getMem (alignToDword (RODATA_BASE + BitVec.ofNat 64 i)) =
        u4.getMem (alignToDword (RODATA_BASE + BitVec.ofNat 64 i)) :=
      hmemW0 _ (by
        intro r hr; simp at hr; subst hr; right
        rw [alignToDword_toNat, roData_addr_toNat i hi]; simp [RODATA_LO]; omega)
    simp only [MachineState.getByte, hmem]; exact hro4 i hi
  have hhoutW1 : HoutAt w1 ans := by
    have hdisj : ∀ off ≤ 24, w1.getMem (ADDR_HOUT + BitVec.ofNat 64 off) = u4.getMem (ADDR_HOUT + BitVec.ofNat 64 off) := fun off hoff =>
      hmemW0 _ (by intro r hr; simp at hr; subst hr; left; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; simp [ADDR_HOUT]; omega)
    exact ⟨by simpa [BitVec.add_zero] using (hdisj 0 (by decide)).trans (by simpa [BitVec.add_zero] using hhout4.1),
      (hdisj 8 (by decide)).trans hhout4.2.1, (hdisj 16 (by decide)).trans hhout4.2.2.1,
      (hdisj 24 (by decide)).trans hhout4.2.2.2⟩
  have hds0Sum : ds0.foldl (· + ·) 0 ≤ 128 * htCnt0 l := by
    have hbound : ∀ (n ci x : Nat), (dwUnpack l n ci x).foldl (· + ·) 0 ≤ 128 * n := by
      intro n; induction n with
      | zero => intro _ _; simp [dwUnpack]
      | succ n ih =>
        intro ci x
        rw [dwUnpack, List.foldl_cons, Nat.zero_add, foldl_add_shift]
        have h1 : x % htBase l ci < 128 := lt_trans (Nat.mod_lt x (htBase_pos l ci)) (htBase_lt_128 l ci hl)
        have h2 := ih (ci + 1) (x / htBase l ci)
        omega
    exact hbound (htCnt0 l) 0 (ansWord ans 0).toNat
  have hds0S1 : dwListS1Cnt l 0 ds0 0 ≤ htCnt0 l := by
    have hbound : ∀ (ci : Nat) (xs : List Nat) (a : Nat), dwListS1Cnt l ci xs a ≤ a + xs.length := by
      intro ci xs; induction xs generalizing ci with
      | nil => intro a; simp [dwListS1Cnt]
      | cons x xs ih =>
        intro a; simp only [dwListS1Cnt, List.length_cons]
        by_cases hx : x = htBase l ci - 2
        · simp only [hx, ↓reduceIte]; have := ih (ci + 1) (a + 1); omega
        · simp only [hx, ↓reduceIte]; have := ih (ci + 1) a; omega
    simpa [ds0, dwUnpack_length] using hbound 0 ds0 0
  obtain ⟨w2, stW1, cycW1, hstW1Le, hcycW1Le, hstW1, hw2pc, hw2_5, hw2_6, hw2_11, hw2_12, hw2_14,
    hw2_15, hw2_16, hw2_17, hw2_31, hw2Dig, hw2Oth, hregsW1, hmemW1⟩ :=
    dw_word_iter hcode l 1 (htCnt0 l) (ds0.foldl (· + ·) 0) (dwListS1Cnt l 0 ds0 0) (dwListS1Idx l 0 ds0 0)
      hl (by decide) ans w1 hroW1 hhoutW1 (by simpa using hw1pc) hw1_5 hw1_6 hw1_11 hw1_12
      (by simpa using hw1_14) (by simpa using hw1_15) (by simpa using hw1_16) (by simpa using hw1_17) hw1_31
      (by simp; omega)
  have hroW2 : RoDataAt w2 := fun i hi => by
    have hmem : w2.getMem (alignToDword (RODATA_BASE + BitVec.ofNat 64 i)) =
        w1.getMem (alignToDword (RODATA_BASE + BitVec.ofNat 64 i)) :=
      hmemW1 _ (by
        intro r hr; simp at hr; subst hr; right
        rw [alignToDword_toNat, roData_addr_toNat i hi]; simp [RODATA_LO]; omega)
    simp only [MachineState.getByte, hmem]; exact hroW1 i hi
  have hhoutW2 : HoutAt w2 ans := by
    have hdisj : ∀ off ≤ 24, w2.getMem (ADDR_HOUT + BitVec.ofNat 64 off) = w1.getMem (ADDR_HOUT + BitVec.ofNat 64 off) := fun off hoff =>
      hmemW1 _ (by intro r hr; simp at hr; subst hr; left; rw [BitVec.toNat_add, BitVec.toNat_ofNat]; simp [ADDR_HOUT]; omega)
    exact ⟨by simpa [BitVec.add_zero] using (hdisj 0 (by decide)).trans (by simpa [BitVec.add_zero] using hhoutW1.1),
      (hdisj 8 (by decide)).trans hhoutW1.2.1, (hdisj 16 (by decide)).trans hhoutW1.2.2.1,
      (hdisj 24 (by decide)).trans hhoutW1.2.2.2⟩
  have hds1Sum : ds1.foldl (· + ·) 0 ≤ 128 * htCnt1 l := by
    have hbound : ∀ (n ci x : Nat), (dwUnpack l n ci x).foldl (· + ·) 0 ≤ 128 * n := by
      intro n; induction n with
      | zero => intro _ _; simp [dwUnpack]
      | succ n ih =>
        intro ci x; rw [dwUnpack, List.foldl_cons, Nat.zero_add, foldl_add_shift]
        have h1 : x % htBase l ci < 128 := lt_trans (Nat.mod_lt x (htBase_pos l ci)) (htBase_lt_128 l ci hl)
        have h2 := ih (ci + 1) (x / htBase l ci); omega
    exact hbound (htCnt1 l) (htCnt0 l) (ansWord ans 1).toNat
  have hds1S1 : dwListS1Cnt l (htCnt0 l) ds1 (dwListS1Cnt l 0 ds0 0) ≤ htCnt0 l + htCnt1 l := by
    have hbound : ∀ (ci : Nat) (xs : List Nat) (a : Nat), dwListS1Cnt l ci xs a ≤ a + xs.length := by
      intro ci xs; induction xs generalizing ci with
      | nil => intro a; simp [dwListS1Cnt]
      | cons x xs ih =>
        intro a; simp only [dwListS1Cnt, List.length_cons]
        by_cases hx : x = htBase l ci - 2
        · simp only [hx, ↓reduceIte]; have := ih (ci + 1) (a + 1); omega
        · simp only [hx, ↓reduceIte]; have := ih (ci + 1) a; omega
    have h := hbound (htCnt0 l) ds1 (dwListS1Cnt l 0 ds0 0)
    rw [show ds1.length = htCnt1 l from dwUnpack_length _ _ _ _] at h; omega
  obtain ⟨w3, stW2, cycW2, hstW2Le, hcycW2Le, hstW2, hw3pc, hw3_5, _, _, _, _,
    hw3_15, hw3_16, hw3_17, _, hw3Dig, hw3Oth, hregsW2, hmemW2⟩ :=
    dw_word_iter hcode l 2 (htCnt0 l + htCnt1 l)
      (ds0.foldl (· + ·) 0 + ds1.foldl (· + ·) 0)
      (dwListS1Cnt l (htCnt0 l) ds1 (dwListS1Cnt l 0 ds0 0))
      (dwListS1Idx l (htCnt0 l) ds1 (dwListS1Idx l 0 ds0 0))
      hl (by decide) ans w2 hroW2 hhoutW2 (by simpa using hw2pc) hw2_5 hw2_6 hw2_11 hw2_12
      (by simpa using hw2_14) (by simpa using hw2_15) (by simpa using hw2_16) (by simpa using hw2_17) hw2_31
      (by simp; omega)
  -- Connect accumulated sum / s1cnt / s1idx / digits to `listToWotsDigits`
  set dsAll := unpackWotsWords l (ansWord ans 0).toNat (ansWord ans 1).toNat (ansWord ans 2).toNat with hdsAllDef
  have hdsAllEq : dsAll = ds0 ++ ds1 ++ ds2 := unpackWotsWords_eq_dwUnpack l hl _ _ _
  have hdsAllLen : dsAll.length = htL l := by
    rw [hdsAllEq, List.length_append, List.length_append, dwUnpack_length, dwUnpack_length, dwUnpack_length]; omega
  have hdsAllLt : ∀ j < htL l, dsAll.getD j 0 < htBase l j := by
    intro j hj
    rw [hdsAllEq]
    by_cases h0 : j < htCnt0 l
    · have h0' : j < (ds0 ++ ds1).length := by rw [List.length_append, dwUnpack_length]; omega
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left h0',
          List.getElem?_append_left (by rw [dwUnpack_length]; exact h0)]
      simpa [List.getD_eq_getElem?_getD] using dwUnpack_lt l (htCnt0 l) 0 (ansWord ans 0).toNat j h0
    · by_cases h1 : j < htCnt0 l + htCnt1 l
      · have h0' : j < (ds0 ++ ds1).length := by rw [List.length_append, dwUnpack_length, dwUnpack_length]; omega
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left h0',
            List.getElem?_append_right (by rw [dwUnpack_length]; omega), dwUnpack_length]
        simpa [List.getD_eq_getElem?_getD, show htCnt0 l + (j - htCnt0 l) = j by omega] using
          dwUnpack_lt l (htCnt1 l) (htCnt0 l) (ansWord ans 1).toNat (j - htCnt0 l) (by omega)
      · rw [List.getD_eq_getElem?_getD,
            List.getElem?_append_right (by rw [List.length_append, dwUnpack_length, dwUnpack_length]; omega),
            List.length_append, dwUnpack_length, dwUnpack_length]
        simpa [List.getD_eq_getElem?_getD, show htCnt0 l + htCnt1 l + (j - (htCnt0 l + htCnt1 l)) = j by omega] using
          dwUnpack_lt l (htCnt2 l) (htCnt0 l + htCnt1 l) (ansWord ans 2).toNat (j - (htCnt0 l + htCnt1 l)) (by omega)
  set d := listToWotsDigits l (ansWord ans 0).toNat (ansWord ans 1).toNat (ansWord ans 2).toNat with hdDef
  have hsumEq : ds0.foldl (· + ·) 0 + ds1.foldl (· + ·) 0 + ds2.foldl (· + ·) 0 = wotsSum l d := by
    have h1 := dwListSum_eq_wotsSum l dsAll hdsAllLen hdsAllLt
    change _ = wotsSum l (fun ci => ⟨dsAll.getD ci.val 0 % htBase l ci.val, Nat.mod_lt _ (htBase_pos l ci.val)⟩)
    rw [← h1, hdsAllEq, List.foldl_append, List.foldl_append,
      ← foldl_add_shift ds2, ← foldl_add_shift ds1]
  have hs1CntEq : dwListS1Cnt l (htCnt0 l + htCnt1 l) ds2 (dwListS1Cnt l (htCnt0 l) ds1 (dwListS1Cnt l 0 ds0 0)) =
      wotsStep1Count l d := by
    have h1 := dwListS1Cnt_eq l dsAll hdsAllLen hdsAllLt
    change _ = wotsStep1Count l (fun ci => ⟨dsAll.getD ci.val 0 % htBase l ci.val, Nat.mod_lt _ (htBase_pos l ci.val)⟩)
    rw [← h1, hdsAllEq, dwListS1Cnt_append, dwListS1Cnt_append, List.length_append,
        dwUnpack_length, dwUnpack_length, Nat.zero_add, Nat.zero_add]
  have hs1IdxEq : dwListS1Idx l (htCnt0 l + htCnt1 l) ds2 (dwListS1Idx l (htCnt0 l) ds1 (dwListS1Idx l 0 ds0 0)) =
      wotsStep1Idx l d := by
    have h1 := dwListS1Idx_eq l dsAll hdsAllLen hdsAllLt
    change _ = wotsStep1Idx l (fun ci => ⟨dsAll.getD ci.val 0 % htBase l ci.val, Nat.mod_lt _ (htBase_pos l ci.val)⟩)
    rw [← h1, hdsAllEq, dwListS1Idx_append, dwListS1Idx_append, List.length_append,
        dwUnpack_length, dwUnpack_length, Nat.zero_add, Nat.zero_add]
  have hw3DigAll : DigitsAt w3 l d := by
    intro ci
    have hval : (d ci).val = dsAll.getD ci.val 0 := Nat.mod_eq_of_lt (hdsAllLt ci.val ci.isLt)
    rw [hval, hdsAllEq]
    by_cases h0 : ci.val < htCnt0 l
    · have h0' : ci.val < (ds0 ++ ds1).length := by rw [List.length_append, dwUnpack_length]; omega
      have hgd : (ds0 ++ ds1 ++ ds2).getD ci.val 0 = ds0.getD ci.val 0 := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left h0',
            List.getElem?_append_left (by rw [dwUnpack_length]; exact h0), List.getD_eq_getElem?_getD]
      rw [hgd,
        hw3Oth _ (Or.inl (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; simp [ADDR_DIGITS]; omega)),
        hw2Oth _ (Or.inl (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; simp [ADDR_DIGITS]; omega))]
      simpa using hw1Dig ci.val h0
    · by_cases h1 : ci.val < htCnt0 l + htCnt1 l
      · have h0' : ci.val < (ds0 ++ ds1).length := by rw [List.length_append, dwUnpack_length, dwUnpack_length]; omega
        have hgd : (ds0 ++ ds1 ++ ds2).getD ci.val 0 = ds1.getD (ci.val - htCnt0 l) 0 := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_left h0',
              List.getElem?_append_right (by rw [dwUnpack_length]; omega), dwUnpack_length, List.getD_eq_getElem?_getD]
        rw [hgd, hw3Oth _ (Or.inl (by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; simp [ADDR_DIGITS]; omega))]
        simpa [show htCnt0 l + (ci.val - htCnt0 l) = ci.val by omega] using hw2Dig (ci.val - htCnt0 l) (by simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceIte]; omega)
      · have hgd : (ds0 ++ ds1 ++ ds2).getD ci.val 0 = ds2.getD (ci.val - (htCnt0 l + htCnt1 l)) 0 := by
          rw [List.getD_eq_getElem?_getD,
              List.getElem?_append_right (by rw [List.length_append, dwUnpack_length, dwUnpack_length]; omega),
              List.length_append, dwUnpack_length, dwUnpack_length, List.getD_eq_getElem?_getD]
        rw [hgd]
        have hciLt := ci.isLt
        simpa [show htCnt0 l + htCnt1 l + (ci.val - (htCnt0 l + htCnt1 l)) = ci.val by omega] using
          hw3Dig (ci.val - (htCnt0 l + htCnt1 l)) (by simp only [show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide, ↓reduceIte]; omega)
  have hregsW : RegsPreserved decodeWotsClob s w3 :=
    ((hregs4.trans hregsW0 (fun _ h => h) (fun _ h => h)).trans hregsW1 (fun _ h => h) (fun _ h => h)).trans
      hregsW2 (fun _ h => h) (fun _ h => h)
  have hmemW : MemEqOutside [(0x1300, 0x1320), (0x1360, 0x1368)] s w3 := fun a ha => by
    have ha0 : ∀ r ∈ [(0x1300, 0x1320)], a.toNat < r.1 ∨ r.2 ≤ a.toNat := fun r hr => by
      simp at hr; subst hr; exact ha (0x1300, 0x1320) List.mem_cons_self
    exact (hmemW2 a ha0).trans ((hmemW1 a ha0).trans ((hmemW0 a ha0).trans (hmem4 a)))
  have hstW : Steps image s (26 + stW0 + stW1 + stW2) (26 + cycW0 + cycW1 + cycW2) w3 :=
    Steps.of_eq (((hstPre.trans hstW0).trans hstW1).trans hstW2) (by omega) (by omega)
  simp only [↓reduceIte, show (1 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide] at hstW0Le hcycW0Le hstW1Le hcycW1Le hstW2Le hcycW2Le
  have hstWBound : 26 + stW0 + stW1 + stW2 ≤ 418 := by omega
  have hcycWBound : 26 + cycW0 + cycW1 + cycW2 ≤ 558 := by omega
  -- 7. Check `sum = htV l` (`lhu` at `50` + `dwChkSum` at `51`) and `s1_cnt ≤ 1` (`dwChkS1` at `52..54`)
  have hw3pc' : w3.pc = base + BitVec.ofNat 64 (4 * 50) := by simpa using hw3pc
  have hroW3 : RoDataAt w3 := fun i hi => by
    have hmem : w3.getMem (alignToDword (RODATA_BASE + BitVec.ofNat 64 i)) =
        s.getMem (alignToDword (RODATA_BASE + BitVec.ofNat 64 i)) :=
      hmemW _ (by
        intro r hr; rcases List.mem_cons.mp hr with rfl | h1
        · right; rw [alignToDword_toNat, roData_addr_toNat i hi]; simp [RODATA_LO]; omega
        · simp at h1; subst h1; right; rw [alignToDword_toNat, roData_addr_toNat i hi]; simp [RODATA_LO]; omega)
    simp only [MachineState.getByte, hmem]; exact hro i hi
  have hlhuAddr : w3.getReg .x5 + signExtend12 0x30#12 = RODATA_BASE + BitVec.ofNat 64 (400 + 64 * l + 0x30) := by
    rw [hw3_5, show signExtend12 0x30#12 = BitVec.ofNat 64 0x30 from rfl]
    exact htParamAddr_eq l hl 0x30 (by decide)
  have hlhu := Steps.of_lhu (rd := .x7) (rs1 := .x5) (off := 0x30#12)
    (by rw [dwFetch50 hcode w3 hw3pc']; rfl)
    (by
      rw [hlhuAddr]; apply accessValid_of_nat
      · rw [roData_addr_toNat _ (by unfold D_LAYERS RODATA_LEN at *; omega)]
        simp only [RODATA_LO, MEMORY_BYTES]; unfold D_LAYERS at hl; omega
      · rw [roData_addr_toNat _ (by unfold D_LAYERS RODATA_LEN at *; omega)]; simp only [RODATA_LO]; omega)
  set w4 := (w3.setReg .x7 ((w3.getHalfword (w3.getReg .x5 + signExtend12 0x30#12)).zeroExtend 64)).setPC (w3.pc + 4#64) with hw4
  have hw4pc : w4.pc = base + BitVec.ofNat 64 (4 * 51) := by change w3.pc + 4#64 = _; rw [hw3pc', BitVec.add_assoc]; rfl
  have hw4_7 : w4.getReg .x7 = BitVec.ofNat 64 (htV l) := by
    rw [hw4, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hlhuAddr,
        roData_getHalfword hroW3 (400 + 64 * l + 0x30) (by omega) (by unfold D_LAYERS RODATA_LEN at *; omega),
        hrp.2.2.2.2.2.2.2.2.2.2.2.1]
    apply BitVec.eq_of_toNat_eq; simp [BitVec.zeroExtend]; omega
  have hw4_15 : w4.getReg .x15 = BitVec.ofNat 64 (wotsSum l d) := by
    rw [hw4, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), ← hsumEq]
    simpa using hw3_15
  have hw4_16 : w4.getReg .x16 = BitVec.ofNat 64 (wotsStep1Count l d) := by
    rw [hw4, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), ← hs1CntEq]
    simpa using hw3_16
  have hw4_17 : w4.getReg .x17 = BitVec.ofNat 64 (wotsStep1Idx l d) := by
    rw [hw4, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide), ← hs1IdxEq]
    simpa using hw3_17
  have hregsW4 : RegsPreserved decodeWotsClob s w4 := fun r hr => by
    have h7 : r ≠ .x7 := fun h => hr (by simp [decodeWotsClob, h])
    rw [hw4, MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ h7.symm, hregsW r hr]
  have hmemW4 : MemEqOutside [(0x1300, 0x1320), (0x1360, 0x1368)] s w4 := fun a ha => by
    rw [hw4, MachineState.getMem_setPC, MachineState.getMem_setReg]; exact hmemW a ha
  have hsubSum : CodeAt image (base + BitVec.ofNat 64 (4 * 51)) dwChkSum := dwChkSum_at hcode
  have hstSum := symRun_reloc dwSymSum dwIndepSum hsubSum w4 hw4pc trivial
  set w5 := dwSymSum.res.st.toState w4 (dwSymSum.res.pc.eval w4 + (base + BitVec.ofNat 64 (4 * 51) - 0x1000#64)) with hw5
  have hregsW5 : RegsPreserved decodeWotsClob s w5 := hregsW4.trans (SymState.regsPreserved dwPresSum w4 _) (fun _ h => h) (fun _ h => h)
  have hmemW5 : MemEqOutside [(0x1300, 0x1320), (0x1360, 0x1368)] s w5 := fun a ha => (SymState.memEq_of_nil dwNilSum w4 _ a).trans (hmemW4 a ha)
  have hsumLt : wotsSum l d < 2 ^ 64 := by
    rw [← hsumEq]
    have hds2Sum : ds2.foldl (· + ·) 0 ≤ 128 * htCnt2 l := by
      have hbound : ∀ (n ci x : Nat), (dwUnpack l n ci x).foldl (· + ·) 0 ≤ 128 * n := by
        intro n; induction n with
        | zero => intro _ _; simp [dwUnpack]
        | succ n ih =>
          intro ci x; rw [dwUnpack, List.foldl_cons, Nat.zero_add, foldl_add_shift]
          have h1 : x % htBase l ci < 128 := lt_trans (Nat.mod_lt x (htBase_pos l ci)) (htBase_lt_128 l ci hl)
          have h2 := ih (ci + 1) (x / htBase l ci); omega
      exact hbound (htCnt2 l) (htCnt0 l + htCnt1 l) (ansWord ans 2).toNat
    omega
  have hs1Lt : wotsStep1Count l d < 2 ^ 64 := by
    have : wotsStep1Count l d ≤ htL l := by
      unfold wotsStep1Count
      calc (Finset.univ.filter _).card ≤ (Finset.univ : Finset (Fin (htL l))).card := Finset.card_filter_le _ _
        _ = htL l := by simp
    omega
  have hstSum_eq : dwSymSum.res.steps = 1 ∧ dwSymSum.res.cycles = 1 := ⟨rfl, rfl⟩
  by_cases hsumOk : wotsSum l d = htV l
  swap
  · have hw5pc : w5.pc = base + BitVec.ofNat 64 (4 * 59) := by
      simp only [hw5, SymState.toState_pc, dwSymSum.res, E.eval, CmpOp.eval, hw4_15, hw4_7]
      have hne : (BitVec.ofNat 64 (wotsSum l d) != BitVec.ofNat 64 (htV l)) = true := by
        simp only [bne_iff_ne, ne_eq]
        intro heq; apply hsumOk
        have := congrArg BitVec.toNat heq
        rw [bv_ofNat_toNat_of_lt hsumLt, bv_ofNat_toNat_of_lt (by omega)] at this; exact this
      simp only [hne, ↓reduceIte]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 51)) (BitVec.ofNat 64 (4 * 8))
    exact hfail w5 (26 + stW0 + stW1 + stW2 + 2) (26 + cycW0 + cycW1 + cycW2 + 2)
      (by omega) (by omega) (Steps.of_eq ((hstW.trans hlhu).trans hstSum) (by omega) (by omega))
      hw5pc hregsW5 hmemW5 (by unfold decodeHWots ValidWots; simp [hw3, hw0, hw1, hw2, ← hdDef, hsumOk])
  have hw5pc : w5.pc = base + BitVec.ofNat 64 (4 * 52) := by
    simp only [hw5, SymState.toState_pc, dwSymSum.res, E.eval, CmpOp.eval, hw4_15, hw4_7, hsumOk,
      bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 51)) (BitVec.ofNat 64 (4 * 1))
  have hsubS1 : CodeAt image (base + BitVec.ofNat 64 (4 * 52)) dwChkS1 := dwChkS1_at hcode
  have hstS1 := symRun_reloc dwSymS1 dwIndepS1 hsubS1 w5 hw5pc trivial
  have hstS1_eq : dwSymS1.res.steps = 2 ∧ dwSymS1.res.cycles = 2 := ⟨rfl, rfl⟩
  set w6 := dwSymS1.res.st.toState w5 (dwSymS1.res.pc.eval w5 + (base + BitVec.ofNat 64 (4 * 52) - 0x1000#64)) with hw6
  have hregsW6 : RegsPreserved decodeWotsClob s w6 := hregsW5.trans (SymState.regsPreserved dwPresS1 w5 _) (fun _ h => h) (fun _ h => h)
  have hmemW6 : MemEqOutside [(0x1300, 0x1320), (0x1360, 0x1368)] s w6 := fun a ha => (SymState.memEq_of_nil dwNilS1 w5 _ a).trans (hmemW5 a ha)
  have hw5_16 : w5.getReg .x16 = BitVec.ofNat 64 (wotsStep1Count l d) := by
    simp only [hw5, SymState.toState_getReg, dwSymSum.res, RegFile.get, E.eval, hw4_16]
  have hw5_17 : w5.getReg .x17 = BitVec.ofNat 64 (wotsStep1Idx l d) := by
    simp only [hw5, SymState.toState_getReg, dwSymSum.res, RegFile.get, E.eval, hw4_17]
  by_cases hs1Ok : wotsStep1Count l d ≤ 1
  swap
  · have hw6pc : w6.pc = base + BitVec.ofNat 64 (4 * 59) := by
      simp only [hw6, SymState.toState_pc, dwSymS1.res, E.eval, CmpOp.eval, hw5_16]
      have hlt : BitVec.ult 1#64 (BitVec.ofNat 64 (wotsStep1Count l d)) = true := by
        simp only [BitVec.ult, bv_ofNat_toNat_of_lt hs1Lt, show (1#64 : Word).toNat = 1 from rfl, decide_eq_true_eq]; omega
      simp only [hlt, ↓reduceIte]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 52)) (BitVec.ofNat 64 (4 * 7))
    exact hfail w6 (26 + stW0 + stW1 + stW2 + 4) (26 + cycW0 + cycW1 + cycW2 + 4)
      (by omega) (by omega) (Steps.of_eq (((hstW.trans hlhu).trans hstSum).trans hstS1) (by omega) (by omega))
      hw6pc hregsW6 hmemW6 (by unfold decodeHWots ValidWots; simp [hw3, hw0, hw1, hw2, ← hdDef, hs1Ok])
  -- 8. Acceptance (`dwOk` at `[54..58)` + `ret` at `58`)
  have hw6pc : w6.pc = base + BitVec.ofNat 64 (4 * 54) := by
    simp only [hw6, SymState.toState_pc, dwSymS1.res, E.eval, CmpOp.eval, hw5_16]
    have hlt : BitVec.ult 1#64 (BitVec.ofNat 64 (wotsStep1Count l d)) = false := by
      simp only [BitVec.ult, bv_ofNat_toNat_of_lt hs1Lt, show (1#64 : Word).toNat = 1 from rfl, decide_eq_false_iff_not]; omega
    simp only [hlt, Bool.false_eq_true, ↓reduceIte]
    exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 52)) (BitVec.ofNat 64 (4 * 2))
  have hsubOk : CodeAt image (base + BitVec.ofNat 64 (4 * 54)) dwOk := dwOk_at hcode
  have hstOk := symRun_reloc dwSymOk dwIndepOk hsubOk w6 hw6pc trivial
  have hstOk_eq : dwSymOk.res.steps = 4 ∧ dwSymOk.res.cycles = 4 := ⟨rfl, rfl⟩
  set w7 := dwSymOk.res.st.toState w6 (dwSymOk.res.pc.eval w6 + (base + BitVec.ofNat 64 (4 * 54) - 0x1000#64)) with hw7
  have hw7pc : w7.pc = base + BitVec.ofNat 64 (4 * 58) := by
    simp only [hw7, SymState.toState_pc, dwSymOk.res, E.eval]
    exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 54)) (BitVec.ofNat 64 (4 * 4))
  have hret := Steps.of_ret hcode 58 dwIdx58 w7 hw7pc
  have hregsAll : RegsPreserved decodeWotsClob s w7 :=
    hregsW6.trans (SymState.regsPreserved dwPresOk w6 _) (fun _ h => h) (fun _ h => h)
  have hmemOk : MemEqOutside [(0x1300, 0x1320), (0x1360, 0x1368)] w6 w7 := SymState.memEqOutside w6 _ (by
    intro kv hkv addr had
    have hdisj := had (0x1360, 0x1368) (by simp)
    simp only [dwSymOk.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl
    simp only [Addr.eval]
    intro heq; have := congrArg BitVec.toNat heq; simp at this; omega)
  have hdecSome : decodeHWots l ans = some d := by
    unfold decodeHWots ValidWots; simp [hw3, hw0, hw1, hw2, ← hdDef, hsumOk, hs1Ok]
  refine ⟨w7.setPC (w7.getReg .x1 &&& ~~~1#64), 26 + stW0 + stW1 + stW2 + 9, 26 + cycW0 + cycW1 + cycW2 + 9,
    by omega, by omega,
    Steps.of_eq (((((hstW.trans hlhu).trans hstSum).trans hstS1).trans hstOk).trans hret) (by omega) (by omega),
    by change w7.getReg .x1 &&& ~~~1#64 = _; rw [hregsAll .x1 (by decide)],
    by rw [hdecSome]; simp [MachineState.getReg_setPC, hw7, dwSymOk.res, RegFile.get, E.eval],
    ?_,
    fun r hr => by rw [MachineState.getReg_setPC]; exact hregsAll r hr,
    fun a ha => by rw [MachineState.getMem_setPC]; exact (hmemOk a ha).trans (hmemW6 a ha)⟩
  intro d' hd'
  rw [hdecSome] at hd'; injection hd' with hdeq; subst hdeq
  refine ⟨?_, ?_⟩
  · intro ci
    rw [getByte_setPC]
    have hkeep : w7.getMem (alignToDword (ADDR_DIGITS + BitVec.ofNat 64 ci.val)) =
        w3.getMem (alignToDword (ADDR_DIGITS + BitVec.ofNat 64 ci.val)) := by
      have hdisj : ∀ r ∈ ([(0x1360, 0x1368)] : List (Nat × Nat)),
          (alignToDword (ADDR_DIGITS + BitVec.ofNat 64 ci.val)).toNat < r.1 ∨
          r.2 ≤ (alignToDword (ADDR_DIGITS + BitVec.ofNat 64 ci.val)).toNat := by
        intro r hr; simp at hr; subst hr; left
        rw [alignToDword_toNat, BitVec.toNat_add, BitVec.toNat_ofNat]; simp [ADDR_DIGITS]; omega
      have h76 : w7.getMem (alignToDword (ADDR_DIGITS + BitVec.ofNat 64 ci.val)) =
          w6.getMem (alignToDword (ADDR_DIGITS + BitVec.ofNat 64 ci.val)) :=
        SymState.memEqOutside (ranges := [(0x1360, 0x1368)]) w6 _ (by
          intro kv hkv addr had
          have h0 := had (0x1360, 0x1368) List.mem_cons_self
          simp only [dwSymOk.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
          rcases hkv with rfl; simp only [Addr.eval]; intro heq
          have := congrArg BitVec.toNat heq; simp at this; omega) _ hdisj
      rw [h76, SymState.memEq_of_nil dwNilS1 w5 _, SymState.memEq_of_nil dwNilSum w4 _,
          hw4, MachineState.getMem_setPC, MachineState.getMem_setReg]
    simp only [MachineState.getByte, hkeep]
    exact hw3DigAll ci
  · rw [MachineState.getMem_setPC]
    simp only [hw7, SymState.toState_getMem, dwSymOk.res, memEval, Addr.eval, E.eval, ADDR_CTRS,
      show (0x1340#64 + 32#64 = 0x1360#64) from rfl, ite_true,
      hw6, SymState.toState_getReg, dwSymS1.res, RegFile.get, hw5_17]

end ShrincsGolfCandidate.Cubic3S.Machine.DecodeWots
