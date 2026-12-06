import ShrincsGolfCandidate.Lib.FracCodec
import ShrincsGolfCandidate.Cubic3S.Params
import ShrincsGolfCandidate.Cubic3S.Wire
import ShrincsGolfCandidate.Cubic3S.Machine.Base
import ShrincsGolfCandidate.Cubic3S.Machine.StepMem
import ShrincsGolfCandidate.Cubic3S.Machine.SigMem
import ShrincsGolfCandidate.Cubic3S.Machine.SigUnpackS4

/-!
# `Cubic3S` signature unpacking: stage 5 (`us_zchk`) (`SigUnpackS5.lean`)

Split of the former monolithic `SigUnpack.lean`; the literal RV64IM blocks live in the generated
`SigUnpackBlocksA` / `SigUnpackBlocksB` (`tools/lean_emit_v2.py`, sha256-pinned to `Images.lean`).
-/

namespace ShrincsGolfCandidate.Cubic3S.Machine.SigUnpack

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.Lib
open ShrincsGolfCandidate.Lib.Rv
open ShrincsGolfCandidate.Cubic3S
open ShrincsGolfCandidate.Cubic3S.Wire
open ShrincsGolfCandidate.Cubic3S.Machine.Images
open ShrincsGolfCandidate.Cubic3S.Machine.AutoLayout
open ShrincsGolfCandidate.Cubic3S.Machine.Base
open ShrincsGolfCandidate.Cubic3S.Machine.StepMem
open ShrincsGolfCandidate.Cubic3S.Machine.SigMem
open ShrincsGolfCandidate.Cubic3S.Machine.SigUnpackBlocks

/-! ### Stage 5 (`us_zchk`): zero check on `LIMBS[0..36]` -/

theorem us_zchk_pass {image : Image} {base : Word}
    (hcode : CodeAt image base unpackSigCode) (ls : List Nat)
    (_hlen : ls.length = N_LIMBS) (hzero : ∀ j < 37, ls.getD j 0 = 0) :
    ∀ (rem i : Nat) (_hsum : i + (rem + 1) = 37) (s : MachineState),
      s.pc = base + BitVec.ofNat 64 (4 * 109) →
      s.getReg .x5 = limbA i →
      s.getReg .x6 = limbA 37 →
      s.getReg .x9 = BitVec.ofNat 64 1161 →
      LimbsAt s ls →
      ∃ t : MachineState, Steps image s (4 * (rem + 1)) (4 * (rem + 1)) t ∧
        t.pc = base + BitVec.ofNat 64 (4 * 113) ∧
        t.getReg .x9 = BitVec.ofNat 64 1161 ∧
        RegsPreserved usBodyClob s t ∧
        (∀ a, t.getMem a = s.getMem a) := by
  intro rem
  induction rem with
  | zero =>
    intro i hsum s hpc hx5 hx6 hx9 hlimbs
    have hi : i = 36 := by omega
    subst hi
    have hlwu_f : fetch image s = some (.base (.LWU .x7 .x5 0#12)) := by
      rw [usFetch109 hcode s hpc, decode_lwu_t2_t0]
    have hlwu_v : accessValid (s.getReg .x5 + signExtend12 0#12) 4 = true := by
      rw [hx5, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]; exact limbA_valid (by decide)
    have hst0 := Steps.of_lwu hlwu_f hlwu_v
    set s1 := (s.setReg .x7 ((s.getWord32 (s.getReg .x5 + signExtend12 0#12)).zeroExtend 64)).setPC (s.pc + 4#64) with hs1
    have hs1pc : s1.pc = base + BitVec.ofNat 64 (4 * 110) := by
      simp only [hs1, hpc, BitVec.add_assoc]; rfl
    have hs1_7 : s1.getReg .x7 = 0#64 := by
      rw [hs1, MachineState.getReg_setPC, MachineState.getReg_setReg_eq, hx5,
        show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
      · have hw0 : (s.getWord32 (limbA 36)).toNat = 0 := by
          rw [hlimbs 36 (by unfold N_LIMBS SMALL_LIMBS; decide)]; exact hzero 36 (by decide)
        rw [← beq_iff_eq, bv32_zeroExtend_eq_zero_iff, hw0]; rfl
      · decide
    have hs1_5 : s1.getReg .x5 = limbA 36 := by
      simp only [hs1, MachineState.getReg_setPC]; rw [MachineState.getReg_setReg_ne _ _ _ _ (by decide), hx5]
    have hs1_6 : s1.getReg .x6 = limbA 37 := by
      simp only [hs1, MachineState.getReg_setPC]; rw [MachineState.getReg_setReg_ne _ _ _ _ (by decide), hx6]
    have hs1_9 : s1.getReg .x9 = BitVec.ofNat 64 1161 := by
      simp only [hs1, MachineState.getReg_setPC]; rw [MachineState.getReg_setReg_ne _ _ _ _ (by decide), hx9]
    have hsubBr : CodeAt image (base + BitVec.ofNat 64 (4 * 110)) usBlkZBr := usBlkZBr_at hcode
    have hst1 : Steps image _ 1 1 _ := Steps.of_eq (symRun_reloc usSymZBr usIndepZBr hsubBr s1 hs1pc trivial) rfl rfl
    set s2 := usSymZBr.res.st.toState s1 (usSymZBr.res.pc.eval s1 + (base + BitVec.ofNat 64 (4 * 110) - 0x1000#64)) with hs2
    have hs2pc : s2.pc = base + BitVec.ofNat 64 (4 * 111) := by
      simp only [hs2, SymState.toState_pc, usSymZBr.res, E.eval, CmpOp.eval, hs1_7]
      norm_num; exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 110)) (BitVec.ofNat 64 (4 * 1))
    have hs2_5 : s2.getReg .x5 = limbA 36 := by
      simp only [hs2, SymState.toState_getReg, usSymZBr.res, RegFile.get, E.eval, hs1_5]
    have hs2_6 : s2.getReg .x6 = limbA 37 := by
      simp only [hs2, SymState.toState_getReg, usSymZBr.res, RegFile.get, E.eval, hs1_6]
    have hs2_9 : s2.getReg .x9 = BitVec.ofNat 64 1161 := by
      simp only [hs2, SymState.toState_getReg, usSymZBr.res, RegFile.get, E.eval, hs1_9]
    have hsubN : CodeAt image (base + BitVec.ofNat 64 (4 * 111)) usBlkZNext := usBlkZNext_at hcode
    have hst2 : Steps image _ 2 2 _ := Steps.of_eq (symRun_reloc usSymZNext usIndepZNext hsubN s2 hs2pc trivial) rfl rfl
    set t := usSymZNext.res.st.toState s2 (usSymZNext.res.pc.eval s2 + (base + BitVec.ofNat 64 (4 * 111) - 0x1000#64)) with ht
    have htpc : t.pc = base + BitVec.ofNat 64 (4 * 113) := by
      simp only [ht, SymState.toState_pc, usSymZNext.res, E.eval, BinOp.eval, CmpOp.eval, hs2_5, hs2_6]
      have hult : BitVec.ult (limbA 36 + 4#64) (limbA 37) = false := by
        unfold BitVec.ult; rw [BitVec.toNat_add, limbA_toNat (by decide), limbA_toNat (by decide)]; decide
      rw [hult]; simp only [Bool.false_eq_true, ↓reduceIte]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 111)) (BitVec.ofNat 64 (4 * 2))
    have ht9 : t.getReg .x9 = BitVec.ofNat 64 1161 := by
      simp only [ht, SymState.toState_getReg, usSymZNext.res, RegFile.get, E.eval, hs2_9]
    have hregs0 : RegsPreserved usBodyClob s s1 := fun r hr => by
      simp only [hs1, MachineState.getReg_setPC]; rw [MachineState.getReg_setReg_ne _ _ _ _ (fun h => hr (by simp [usBodyClob, h]))]
    have hregs1 : RegsPreserved usBodyClob s1 s2 := SymState.regsPreserved usPresZBr s1 _
    have hregs2 : RegsPreserved usBodyClob s2 t := SymState.regsPreserved usPresZNext s2 _
    have hmem0 : ∀ a, s1.getMem a = s.getMem a := fun _ => rfl
    have hmem1 : ∀ a, s2.getMem a = s1.getMem a := SymState.memEq_of_nil usMemZBr s1 _
    have hmem2 : ∀ a, t.getMem a = s2.getMem a := SymState.memEq_of_nil usMemZNext s2 _
    exact ⟨t, Steps.of_eq ((hst0.trans hst1).trans hst2) (by omega) (by omega), htpc, ht9,
      (hregs0.trans hregs1 (fun _ h => h) (fun _ h => h)).trans hregs2 (fun _ h => h) (fun _ h => h),
      fun a => by rw [hmem2 a, hmem1 a, hmem0 a]⟩
  | succ rem ih =>
    intro i hsum s hpc hx5 hx6 hx9 hlimbs
    have hi37 : i < 37 := by omega
    have hlwu_f : fetch image s = some (.base (.LWU .x7 .x5 0#12)) := by
      rw [usFetch109 hcode s hpc, decode_lwu_t2_t0]
    have hlwu_v : accessValid (s.getReg .x5 + signExtend12 0#12) 4 = true := by
      rw [hx5, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]; exact limbA_valid (by omega)
    have hst0 := Steps.of_lwu hlwu_f hlwu_v
    set s1 := (s.setReg .x7 ((s.getWord32 (s.getReg .x5 + signExtend12 0#12)).zeroExtend 64)).setPC (s.pc + 4#64) with hs1
    have hs1pc : s1.pc = base + BitVec.ofNat 64 (4 * 110) := by
      simp only [hs1, hpc, BitVec.add_assoc]; rfl
    have hs1_7 : s1.getReg .x7 = 0#64 := by
      rw [hs1, MachineState.getReg_setPC, MachineState.getReg_setReg_eq, hx5,
        show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
      · have hw0 : (s.getWord32 (limbA i)).toNat = 0 := by
          rw [hlimbs i (by unfold N_LIMBS SMALL_LIMBS; omega)]; exact hzero i hi37
        rw [← beq_iff_eq, bv32_zeroExtend_eq_zero_iff, hw0]; rfl
      · decide
    have hs1_5 : s1.getReg .x5 = limbA i := by
      simp only [hs1, MachineState.getReg_setPC]; rw [MachineState.getReg_setReg_ne _ _ _ _ (by decide), hx5]
    have hs1_6 : s1.getReg .x6 = limbA 37 := by
      simp only [hs1, MachineState.getReg_setPC]; rw [MachineState.getReg_setReg_ne _ _ _ _ (by decide), hx6]
    have hs1_9 : s1.getReg .x9 = BitVec.ofNat 64 1161 := by
      simp only [hs1, MachineState.getReg_setPC]; rw [MachineState.getReg_setReg_ne _ _ _ _ (by decide), hx9]
    have hsubBr : CodeAt image (base + BitVec.ofNat 64 (4 * 110)) usBlkZBr := usBlkZBr_at hcode
    have hst1 : Steps image _ 1 1 _ := Steps.of_eq (symRun_reloc usSymZBr usIndepZBr hsubBr s1 hs1pc trivial) rfl rfl
    set s2 := usSymZBr.res.st.toState s1 (usSymZBr.res.pc.eval s1 + (base + BitVec.ofNat 64 (4 * 110) - 0x1000#64)) with hs2
    have hs2pc : s2.pc = base + BitVec.ofNat 64 (4 * 111) := by
      simp only [hs2, SymState.toState_pc, usSymZBr.res, E.eval, CmpOp.eval, hs1_7]
      norm_num; exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 110)) (BitVec.ofNat 64 (4 * 1))
    have hs2_5 : s2.getReg .x5 = limbA i := by
      simp only [hs2, SymState.toState_getReg, usSymZBr.res, RegFile.get, E.eval, hs1_5]
    have hs2_6 : s2.getReg .x6 = limbA 37 := by
      simp only [hs2, SymState.toState_getReg, usSymZBr.res, RegFile.get, E.eval, hs1_6]
    have hs2_9 : s2.getReg .x9 = BitVec.ofNat 64 1161 := by
      simp only [hs2, SymState.toState_getReg, usSymZBr.res, RegFile.get, E.eval, hs1_9]
    have hsubN : CodeAt image (base + BitVec.ofNat 64 (4 * 111)) usBlkZNext := usBlkZNext_at hcode
    have hst2 : Steps image _ 2 2 _ := Steps.of_eq (symRun_reloc usSymZNext usIndepZNext hsubN s2 hs2pc trivial) rfl rfl
    set s3 := usSymZNext.res.st.toState s2 (usSymZNext.res.pc.eval s2 + (base + BitVec.ofNat 64 (4 * 111) - 0x1000#64)) with hs3
    have hs3pc : s3.pc = base + BitVec.ofNat 64 (4 * 109) := by
      simp only [hs3, SymState.toState_pc, usSymZNext.res, E.eval, BinOp.eval, CmpOp.eval, hs2_5, hs2_6]
      have hult : BitVec.ult (limbA i + 4#64) (limbA 37) = true := by
        unfold BitVec.ult; rw [BitVec.toNat_add, limbA_toNat (by omega), limbA_toNat (by decide)]
        simp; omega
      rw [hult]; simp only [↓reduceIte]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 111)) 0xfffffffffffffff8#64
    have hs3_5 : s3.getReg .x5 = limbA (i + 1) := by
      simp only [hs3, SymState.toState_getReg, usSymZNext.res, RegFile.get, E.eval, BinOp.eval, hs2_5]
      apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, limbA_toNat (by omega), limbA_toNat (by omega)]; simp; omega
    have hs3_6 : s3.getReg .x6 = limbA 37 := by
      simp only [hs3, SymState.toState_getReg, usSymZNext.res, RegFile.get, E.eval, hs2_6]
    have hs3_9 : s3.getReg .x9 = BitVec.ofNat 64 1161 := by
      simp only [hs3, SymState.toState_getReg, usSymZNext.res, RegFile.get, E.eval, hs2_9]
    have hregs0 : RegsPreserved usBodyClob s s1 := fun r hr => by
      simp only [hs1, MachineState.getReg_setPC]; rw [MachineState.getReg_setReg_ne _ _ _ _ (fun h => hr (by simp [usBodyClob, h]))]
    have hregs1 : RegsPreserved usBodyClob s1 s2 := SymState.regsPreserved usPresZBr s1 _
    have hregs2 : RegsPreserved usBodyClob s2 s3 := SymState.regsPreserved usPresZNext s2 _
    have hmem0 : ∀ a, s1.getMem a = s.getMem a := fun _ => rfl
    have hmem1 : ∀ a, s2.getMem a = s1.getMem a := SymState.memEq_of_nil usMemZBr s1 _
    have hmem2 : ∀ a, s3.getMem a = s2.getMem a := SymState.memEq_of_nil usMemZNext s2 _
    have hs3_limbs : LimbsAt s3 ls := fun j hj => by
      have := hlimbs j hj; unfold MachineState.getWord32; simp only [hmem2, hmem1, hmem0]; exact this
    obtain ⟨t, htail, htpc, ht9, hregsTail, hmemTail⟩ :=
      ih (i + 1) (by omega) s3 hs3pc hs3_5 hs3_6 hs3_9 hs3_limbs
    exact ⟨t, Steps.of_eq (((hst0.trans hst1).trans hst2).trans htail) (by omega) (by omega),
      htpc, ht9,
      ((hregs0.trans hregs1 (fun _ h => h) (fun _ h => h)).trans hregs2 (fun _ h => h) (fun _ h => h)).trans
        hregsTail (fun _ h => h) (fun _ h => h),
      fun a => by rw [hmemTail a, hmem2 a, hmem1 a, hmem0 a]⟩

theorem us_zchk_fail {image : Image} {base : Word}
    (hcode : CodeAt image base unpackSigCode) (ls : List Nat) (_hlen : ls.length = N_LIMBS) :
    ∀ (rem i : Nat) (_hsum : i + (rem + 1) = 37) (_hne : ∃ j, i ≤ j ∧ j < 37 ∧ ls.getD j 0 ≠ 0) (s : MachineState),
      s.pc = base + BitVec.ofNat 64 (4 * 109) →
      s.getReg .x5 = limbA i →
      s.getReg .x6 = limbA 37 →
      LimbsAt s ls →
      ∃ t : MachineState, ∃ k, k ≤ 4 * rem + 3 ∧ Steps image s k k t ∧
        t.pc = base + BitVec.ofNat 64 (4 * 171) ∧
        t.getReg .x10 = 1#64 ∧
        RegsPreserved usBodyClob s t ∧
        (∀ a, t.getMem a = s.getMem a) := by
  intro rem
  induction rem with
  | zero =>
    intro i hsum hne s hpc hx5 hx6 hlimbs
    have hi : i = 36 := by omega
    subst hi
    obtain ⟨j, hj1, hj2, hjne⟩ := hne
    have hj36 : j = 36 := by omega
    subst hj36
    have hlwu_f : fetch image s = some (.base (.LWU .x7 .x5 0#12)) := by
      rw [usFetch109 hcode s hpc, decode_lwu_t2_t0]
    have hlwu_v : accessValid (s.getReg .x5 + signExtend12 0#12) 4 = true := by
      rw [hx5, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]; exact limbA_valid (by decide)
    have hst0 := Steps.of_lwu hlwu_f hlwu_v
    set s1 := (s.setReg .x7 ((s.getWord32 (s.getReg .x5 + signExtend12 0#12)).zeroExtend 64)).setPC (s.pc + 4#64) with hs1
    have hs1pc : s1.pc = base + BitVec.ofNat 64 (4 * 110) := by
      simp only [hs1, hpc, BitVec.add_assoc]; rfl
    have hs1_ne0 : (s1.getReg .x7 != 0#64) = true := by
      rw [bne_iff_ne]; intro heq
      have hb : ((s1.getReg .x7) == 0#64) = true := beq_iff_eq.mpr heq
      rw [hs1, MachineState.getReg_setPC, MachineState.getReg_setReg_eq, hx5,
        show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero] at hb
      · rw [bv32_zeroExtend_eq_zero_iff, hlimbs 36 (by unfold N_LIMBS SMALL_LIMBS; decide)] at hb
        exact absurd (decide_eq_true_eq.mp hb) hjne
      · decide
    have hsubBr : CodeAt image (base + BitVec.ofNat 64 (4 * 110)) usBlkZBr := usBlkZBr_at hcode
    have hst1 : Steps image _ 1 1 _ := Steps.of_eq (symRun_reloc usSymZBr usIndepZBr hsubBr s1 hs1pc trivial) rfl rfl
    set s2 := usSymZBr.res.st.toState s1 (usSymZBr.res.pc.eval s1 + (base + BitVec.ofNat 64 (4 * 110) - 0x1000#64)) with hs2
    have hs2pc : s2.pc = base + BitVec.ofNat 64 (4 * 170) := by
      rw [hs2]; dsimp only [SymState.toState_pc, usSymZBr.res]
      rw [show E.eval s1 (E.ite CmpOp.ne (.reg .x7) (.c 0#64) (.c 4336#64) (.c 4100#64)) = 4336#64 from by
        simp only [E.eval, CmpOp.eval, hs1_ne0, ↓reduceIte]]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 110)) (BitVec.ofNat 64 (4 * 60))
    have hsubF : CodeAt image (base + BitVec.ofNat 64 (4 * 170)) usBlkFail := usBlkFail_at hcode
    have hst2 : Steps image _ 1 1 _ := Steps.of_eq (symRun_reloc usSymFail usIndepFail hsubF s2 hs2pc trivial) rfl rfl
    set t := usSymFail.res.st.toState s2 (usSymFail.res.pc.eval s2 + (base + BitVec.ofNat 64 (4 * 170) - 0x1000#64)) with ht
    have htpc : t.pc = base + BitVec.ofNat 64 (4 * 171) := by
      simp only [ht, SymState.toState_pc, usSymFail.res, E.eval]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 170)) (BitVec.ofNat 64 (4 * 1))
    have ht10 : t.getReg .x10 = 1#64 := by
      simp only [ht, SymState.toState_getReg, usSymFail.res, RegFile.get, E.eval]
    have hregs0 : RegsPreserved usBodyClob s s1 := fun r hr => by
      simp only [hs1, MachineState.getReg_setPC]; rw [MachineState.getReg_setReg_ne _ _ _ _ (fun h => hr (by simp [usBodyClob, h]))]
    have hregs1 : RegsPreserved usBodyClob s1 s2 := SymState.regsPreserved usPresZBr s1 _
    have hregs2 : RegsPreserved usBodyClob s2 t := SymState.regsPreserved usPresFail s2 _
    have hmem1 : ∀ a, s2.getMem a = s1.getMem a := SymState.memEq_of_nil usMemZBr s1 _
    have hmem2 : ∀ a, t.getMem a = s2.getMem a := SymState.memEq_of_nil usMemFail s2 _
    exact ⟨t, 3, by decide, Steps.of_eq ((hst0.trans hst1).trans hst2) (by omega) (by omega),
      htpc, ht10, (hregs0.trans hregs1 (fun _ h => h) (fun _ h => h)).trans hregs2 (fun _ h => h) (fun _ h => h),
      fun a => by rw [hmem2 a, hmem1 a]; rfl⟩
  | succ rem ih =>
    intro i hsum hne s hpc hx5 hx6 hlimbs
    have hi37 : i < 37 := by omega
    have hlwu_f : fetch image s = some (.base (.LWU .x7 .x5 0#12)) := by
      rw [usFetch109 hcode s hpc, decode_lwu_t2_t0]
    have hlwu_v : accessValid (s.getReg .x5 + signExtend12 0#12) 4 = true := by
      rw [hx5, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]; exact limbA_valid (by omega)
    have hst0 := Steps.of_lwu hlwu_f hlwu_v
    set s1 := (s.setReg .x7 ((s.getWord32 (s.getReg .x5 + signExtend12 0#12)).zeroExtend 64)).setPC (s.pc + 4#64) with hs1
    have hs1pc : s1.pc = base + BitVec.ofNat 64 (4 * 110) := by
      simp only [hs1, hpc, BitVec.add_assoc]; rfl
    have hs1_5 : s1.getReg .x5 = limbA i := by
      simp only [hs1, MachineState.getReg_setPC]; rw [MachineState.getReg_setReg_ne _ _ _ _ (by decide), hx5]
    have hs1_6 : s1.getReg .x6 = limbA 37 := by
      simp only [hs1, MachineState.getReg_setPC]; rw [MachineState.getReg_setReg_ne _ _ _ _ (by decide), hx6]
    have hregs0 : RegsPreserved usBodyClob s s1 := fun r hr => by
      simp only [hs1, MachineState.getReg_setPC]; rw [MachineState.getReg_setReg_ne _ _ _ _ (fun h => hr (by simp [usBodyClob, h]))]
    by_cases hiz : ls.getD i 0 = 0
    · have hs1_7 : s1.getReg .x7 = 0#64 := by
        rw [hs1, MachineState.getReg_setPC, MachineState.getReg_setReg_eq, hx5,
          show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
        · rw [← beq_iff_eq, bv32_zeroExtend_eq_zero_iff, hlimbs i (by unfold N_LIMBS SMALL_LIMBS; omega), hiz]; rfl
        · decide
      have hsubBr : CodeAt image (base + BitVec.ofNat 64 (4 * 110)) usBlkZBr := usBlkZBr_at hcode
      have hst1 : Steps image _ 1 1 _ := Steps.of_eq (symRun_reloc usSymZBr usIndepZBr hsubBr s1 hs1pc trivial) rfl rfl
      set s2 := usSymZBr.res.st.toState s1 (usSymZBr.res.pc.eval s1 + (base + BitVec.ofNat 64 (4 * 110) - 0x1000#64)) with hs2
      have hs2pc : s2.pc = base + BitVec.ofNat 64 (4 * 111) := by
        simp only [hs2, SymState.toState_pc, usSymZBr.res, E.eval, CmpOp.eval, hs1_7]
        norm_num; exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 110)) (BitVec.ofNat 64 (4 * 1))
      have hs2_5 : s2.getReg .x5 = limbA i := by
        simp only [hs2, SymState.toState_getReg, usSymZBr.res, RegFile.get, E.eval, hs1_5]
      have hs2_6 : s2.getReg .x6 = limbA 37 := by
        simp only [hs2, SymState.toState_getReg, usSymZBr.res, RegFile.get, E.eval, hs1_6]
      have hsubN : CodeAt image (base + BitVec.ofNat 64 (4 * 111)) usBlkZNext := usBlkZNext_at hcode
      have hst2 : Steps image _ 2 2 _ := Steps.of_eq (symRun_reloc usSymZNext usIndepZNext hsubN s2 hs2pc trivial) rfl rfl
      set s3 := usSymZNext.res.st.toState s2 (usSymZNext.res.pc.eval s2 + (base + BitVec.ofNat 64 (4 * 111) - 0x1000#64)) with hs3
      have hs3pc : s3.pc = base + BitVec.ofNat 64 (4 * 109) := by
        simp only [hs3, SymState.toState_pc, usSymZNext.res, E.eval, BinOp.eval, CmpOp.eval, hs2_5, hs2_6]
        have hult : BitVec.ult (limbA i + 4#64) (limbA 37) = true := by
          unfold BitVec.ult; rw [BitVec.toNat_add, limbA_toNat (by omega), limbA_toNat (by decide)]
          simp; omega
        rw [hult]; simp only [↓reduceIte]
        exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 111)) 0xfffffffffffffff8#64
      have hs3_5 : s3.getReg .x5 = limbA (i + 1) := by
        simp only [hs3, SymState.toState_getReg, usSymZNext.res, RegFile.get, E.eval, BinOp.eval, hs2_5]
        apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_add, limbA_toNat (by omega), limbA_toNat (by omega)]; simp; omega
      have hs3_6 : s3.getReg .x6 = limbA 37 := by
        simp only [hs3, SymState.toState_getReg, usSymZNext.res, RegFile.get, E.eval, hs2_6]
      have hregs1 : RegsPreserved usBodyClob s1 s2 := SymState.regsPreserved usPresZBr s1 _
      have hregs2 : RegsPreserved usBodyClob s2 s3 := SymState.regsPreserved usPresZNext s2 _
      have hmem1 : ∀ a, s2.getMem a = s1.getMem a := SymState.memEq_of_nil usMemZBr s1 _
      have hmem2 : ∀ a, s3.getMem a = s2.getMem a := SymState.memEq_of_nil usMemZNext s2 _
      have hs3_limbs : LimbsAt s3 ls := fun k hk => by
        have := hlimbs k hk; unfold MachineState.getWord32; simp only [hmem2, hmem1]; exact this
      obtain ⟨j, hj1, hj2, hjne⟩ := hne
      have hne' : ∃ j, i + 1 ≤ j ∧ j < 37 ∧ ls.getD j 0 ≠ 0 := ⟨j,
        (if heq : j = i then False.elim (hjne (heq ▸ hiz)) else (by omega)), hj2, hjne⟩
      obtain ⟨t, ktail, hktail, htail, htpc, ht10, hregsTail, hmemTail⟩ :=
        ih (i + 1) (by omega) hne' s3 hs3pc hs3_5 hs3_6 hs3_limbs
      exact ⟨t, 4 + ktail, by omega, Steps.of_eq (((hst0.trans hst1).trans hst2).trans htail) (by omega) (by omega),
        htpc, ht10,
        ((hregs0.trans hregs1 (fun _ h => h) (fun _ h => h)).trans hregs2 (fun _ h => h) (fun _ h => h)).trans
          hregsTail (fun _ h => h) (fun _ h => h),
        fun a => by rw [hmemTail a, hmem2 a, hmem1 a]; rfl⟩
    · have hs1_ne0 : (s1.getReg .x7 != 0#64) = true := by
        rw [bne_iff_ne]; intro heq
        have hb : ((s1.getReg .x7) == 0#64) = true := beq_iff_eq.mpr heq
        rw [hs1, MachineState.getReg_setPC, MachineState.getReg_setReg_eq, hx5,
          show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero] at hb
        · rw [bv32_zeroExtend_eq_zero_iff, hlimbs i (by unfold N_LIMBS SMALL_LIMBS; omega)] at hb
          exact absurd (decide_eq_true_eq.mp hb) hiz
        · decide
      have hsubBr : CodeAt image (base + BitVec.ofNat 64 (4 * 110)) usBlkZBr := usBlkZBr_at hcode
      have hst1 : Steps image _ 1 1 _ := Steps.of_eq (symRun_reloc usSymZBr usIndepZBr hsubBr s1 hs1pc trivial) rfl rfl
      set s2 := usSymZBr.res.st.toState s1 (usSymZBr.res.pc.eval s1 + (base + BitVec.ofNat 64 (4 * 110) - 0x1000#64)) with hs2
      have hs2pc : s2.pc = base + BitVec.ofNat 64 (4 * 170) := by
        rw [hs2]; dsimp only [SymState.toState_pc, usSymZBr.res]
        rw [show E.eval s1 (E.ite CmpOp.ne (.reg .x7) (.c 0#64) (.c 4336#64) (.c 4100#64)) = 4336#64 from by
          simp only [E.eval, CmpOp.eval, hs1_ne0, ↓reduceIte]]
        exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 110)) (BitVec.ofNat 64 (4 * 60))
      have hsubF : CodeAt image (base + BitVec.ofNat 64 (4 * 170)) usBlkFail := usBlkFail_at hcode
      have hst2 : Steps image _ 1 1 _ := Steps.of_eq (symRun_reloc usSymFail usIndepFail hsubF s2 hs2pc trivial) rfl rfl
      set t := usSymFail.res.st.toState s2 (usSymFail.res.pc.eval s2 + (base + BitVec.ofNat 64 (4 * 170) - 0x1000#64)) with ht
      have htpc : t.pc = base + BitVec.ofNat 64 (4 * 171) := by
        simp only [ht, SymState.toState_pc, usSymFail.res, E.eval]
        exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 170)) (BitVec.ofNat 64 (4 * 1))
      have ht10 : t.getReg .x10 = 1#64 := by
        simp only [ht, SymState.toState_getReg, usSymFail.res, RegFile.get, E.eval]
      have hregs1 : RegsPreserved usBodyClob s1 s2 := SymState.regsPreserved usPresZBr s1 _
      have hregs2 : RegsPreserved usBodyClob s2 t := SymState.regsPreserved usPresFail s2 _
      have hmem1 : ∀ a, s2.getMem a = s1.getMem a := SymState.memEq_of_nil usMemZBr s1 _
      have hmem2 : ∀ a, t.getMem a = s2.getMem a := SymState.memEq_of_nil usMemFail s2 _
      exact ⟨t, 3, by omega, Steps.of_eq ((hst0.trans hst1).trans hst2) (by omega) (by omega),
        htpc, ht10,
        (hregs0.trans hregs1 (fun _ h => h) (fun _ h => h)).trans hregs2 (fun _ h => h) (fun _ h => h),
        fun a => by rw [hmem2 a, hmem1 a]; rfl⟩


end ShrincsGolfCandidate.Cubic3S.Machine.SigUnpack
