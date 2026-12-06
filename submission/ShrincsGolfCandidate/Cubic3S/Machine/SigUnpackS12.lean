import ShrincsGolfCandidate.Lib.FracCodec
import ShrincsGolfCandidate.Cubic3S.Params
import ShrincsGolfCandidate.Cubic3S.Wire
import ShrincsGolfCandidate.Cubic3S.Machine.Base
import ShrincsGolfCandidate.Cubic3S.Machine.StepMem
import ShrincsGolfCandidate.Cubic3S.Machine.SigMem
import ShrincsGolfCandidate.Cubic3S.Machine.SigUnpackBase

/-!
# `Cubic3S` signature unpacking: stages 1-2 (`us_rlimbs`, `us_ctr`) (`SigUnpackS12.lean`)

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

/-! ### Stage 1 (`us_rlimbs` + top limb): `SIG[0..1161)` → `LIMBS` -/

theorem testBit_truncate32_of_getBits (s : MachineState) {v : Word} {pos n : Nat}
    (hn : n ≤ 32)
    (hbits : ∀ j < 64, v.getLsbD j = (decide (j < n) && SigBit s (pos + j))) (j : Nat) :
    (v.truncate 32).toNat.testBit j = (decide (j < n) && SigBit s (pos + j)) := by
  apply testBit_word32_sig s hn
  intro k hk
  by_cases hk32 : k < 32
  · have hb := hbits k hk
    simpa [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, hk, hk32] using hb
  · have hkn : ¬ k < n := by omega
    simp [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, hk32, hkn]

theorem us_rlimbs_loop {image : Image} {base : Word}
    (hcode : CodeAt image base unpackSigCode)
    (hgb : CodeAt image (base - 0x44#64) getBitsCode)
    (s0 : MachineState) :
    ∀ (rem i : Nat) (_hsum : i + (rem + 1) = 36) (s : MachineState),
      s.pc = base + BitVec.ofNat 64 (4 * 11) →
      s.getReg .x8 = BitVec.ofNat 64 i →
      s.getReg .x9 = BitVec.ofNat 64 (32 * i) →
      s.getReg .x18 = BitVec.ofNat 64 36 →
      MemEqOutside unpackBodyRanges s0 s →
      (∀ k < i, ∀ j, (s.getWord32 (limbA k)).toNat.testBit j = (decide (j < 32) && SigBit s0 (32 * k + j))) →
      ∃ t : MachineState, ∃ steps, steps ≤ 28 * (rem + 1) ∧ Steps image s steps steps t ∧
        t.pc = base + BitVec.ofNat 64 (4 * 22) ∧
        t.getReg .x9 = BitVec.ofNat 64 (32 * 36) ∧
        RegsPreserved usBodyClob s t ∧
        MemEqOutside unpackBodyRanges s t ∧
        (∀ k < 36, ∀ j, (t.getWord32 (limbA k)).toNat.testBit j = (decide (j < 32) && SigBit s0 (32 * k + j))) := by
  intro rem
  induction rem with
  | zero =>
    intro i hsum s hpc hx8 hx9 hx18 hmem0 hprev
    have hi : i = 35 := by omega
    subst hi
    have hsub0 : CodeAt image (base + BitVec.ofNat 64 (4 * 11)) usBlkRL0 := usBlkRL0_at hcode
    have hst0 : Steps image _ 2 2 _ := Steps.of_eq (symRun_reloc usSymRL0 usIndepRL0 hsub0 s hpc trivial) rfl rfl
    set s1 := usSymRL0.res.st.toState s (usSymRL0.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 11) - 0x1000#64)) with hs1
    have hs1pc : s1.pc = base + BitVec.ofNat 64 (4 * 13) := by
      simp only [hs1, SymState.toState_pc, usSymRL0.res, E.eval]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 11)) (BitVec.ofNat 64 (4 * 2))
    have hregs0 : RegsPreserved usBodyClob s s1 := SymState.regsPreserved usPresRL0 s _
    have hmem01 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil usMemRL0 s _
    obtain ⟨t1, k1, hk1, hst1, ht1pc, ht1bits, hregs1, hmem1⟩ := us_call_getBits hcode hgb 13 (by decide)
      0xf89ff0ef#32 (BitVec.ofNat 21 0x1fff88) rfl decode_jal_13 (by decide) s1 hs1pc (32 * 35) 32
      (by decide) (by decide) (by decide)
      (by simp only [hs1, SymState.toState_getReg, usSymRL0.res, RegFile.get, E.eval, hx9])
      (by simp only [hs1, SymState.toState_getReg, usSymRL0.res, RegFile.get, E.eval])
    have ht1_8 : t1.getReg .x8 = BitVec.ofNat 64 35 := by
      rw [hregs1 .x8 (by decide)]; simp only [hs1, SymState.toState_getReg, usSymRL0.res, RegFile.get, E.eval, hx8]
    have ht1_9 : t1.getReg .x9 = BitVec.ofNat 64 (32 * 35) := by
      rw [hregs1 .x9 (by decide)]; simp only [hs1, SymState.toState_getReg, usSymRL0.res, RegFile.get, E.eval, hx9]
    have ht1_18 : t1.getReg .x18 = BitVec.ofNat 64 36 := by
      rw [hregs1 .x18 (by decide)]; simp only [hs1, SymState.toState_getReg, usSymRL0.res, RegFile.get, E.eval, hx18]
    have hsub1 : CodeAt image (base + BitVec.ofNat 64 (4 * 14)) usBlkRL1 := usBlkRL1_at hcode
    have hst2 : Steps image _ 4 4 _ := Steps.of_eq (symRun_reloc usSymRL1 usIndepRL1 hsub1 t1 ht1pc trivial) rfl rfl
    set s2 := usSymRL1.res.st.toState t1 (usSymRL1.res.pc.eval t1 + (base + BitVec.ofNat 64 (4 * 14) - 0x1000#64)) with hs2
    have hs2pc : s2.pc = base + BitVec.ofNat 64 (4 * 18) := by
      simp only [hs2, SymState.toState_pc, usSymRL1.res, E.eval]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 14)) (BitVec.ofNat 64 (4 * 4))
    have hregs2 : RegsPreserved usBodyClob t1 s2 := SymState.regsPreserved usPresRL1 t1 _
    have hmem2 : ∀ a, s2.getMem a = t1.getMem a := SymState.memEq_of_nil usMemRL1 t1 _
    have hs2_5 : s2.getReg .x5 = limbA 35 := by
      simp only [hs2, SymState.toState_getReg, usSymRL1.res, RegFile.get, E.eval, BinOp.eval, ht1_8]
      have h2 : (2#64 : Word).toNat % 64 = 2 := rfl
      rw [h2, bv_ofNat_shl, show (0x1600#64 : Word) = BitVec.ofNat 64 0x1600 from rfl, bv_ofNat_add]
      unfold limbA; congr 1
    have hs2_12 : s2.getReg .x12 = t1.getReg .x12 := by
      simp only [hs2, SymState.toState_getReg, usSymRL1.res, RegFile.get, E.eval]
    have hsw_f : fetch image s2 = some (.base (.SW .x5 .x12 0#12)) := by
      rw [usFetch18 hcode s2 hs2pc, decode_sw_a2_t0]
    have hsw_v : accessValid (s2.getReg .x5 + signExtend12 0#12) 4 = true := by
      rw [hs2_5, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
      exact limbA_valid (by decide)
    have hst3 := Steps.of_sw hsw_f hsw_v
    set s3 := (s2.setWord32 (s2.getReg .x5 + signExtend12 0#12) ((s2.getReg .x12).truncate 32)).setPC (s2.pc + 4#64) with hs3
    have hs3_addr : s2.getReg .x5 + signExtend12 0#12 = limbA 35 := by
      rw [hs2_5, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
    have hs3pc : s3.pc = base + BitVec.ofNat 64 (4 * 19) := by
      simp only [hs3, hs2pc, BitVec.add_assoc]; rfl
    have hregs3 : RegsPreserved usBodyClob s2 s3 := fun r hr => by simp only [hs3, MachineState.getReg_setPC]; rfl
    have hmem3 : MemEqOutside unpackBodyRanges s2 s3 := by
      intro a ha; simp only [hs3, MachineState.getMem_setPC, hs3_addr]
      exact memEq_of_setWord32_limb (by unfold N_LIMBS SMALL_LIMBS; decide) s2 _ a ha
    have hsub2 : CodeAt image (base + BitVec.ofNat 64 (4 * 19)) usBlkRL2 := usBlkRL2_at hcode
    have hst4 : Steps image s3 3 3 _ := Steps.of_eq (symRun_reloc usSymRL2 usIndepRL2 hsub2 s3 hs3pc trivial) rfl rfl
    set s4 := usSymRL2.res.st.toState s3 (usSymRL2.res.pc.eval s3 + (base + BitVec.ofNat 64 (4 * 19) - 0x1000#64)) with hs4
    have hs3_8 : s3.getReg .x8 = BitVec.ofNat 64 35 := by
      simp only [hs3, MachineState.getReg_setPC, getReg_setWord32, hs2, SymState.toState_getReg, usSymRL1.res, RegFile.get, E.eval, ht1_8]
    have hs3_9 : s3.getReg .x9 = BitVec.ofNat 64 (32 * 35) := by
      simp only [hs3, MachineState.getReg_setPC, getReg_setWord32, hs2, SymState.toState_getReg, usSymRL1.res, RegFile.get, E.eval, ht1_9]
    have hs3_18 : s3.getReg .x18 = BitVec.ofNat 64 36 := by
      simp only [hs3, MachineState.getReg_setPC, getReg_setWord32, hs2, SymState.toState_getReg, usSymRL1.res, RegFile.get, E.eval, ht1_18]
    have hs4pc : s4.pc = base + BitVec.ofNat 64 (4 * 22) := by
      simp only [hs4, SymState.toState_pc, usSymRL2.res, E.eval, BinOp.eval, CmpOp.eval, hs3_8, hs3_18]
      rw [bv_ofNat_add, bv_ult_ofNat (by decide) (by decide)]
      simp only [show ¬ (35 + 1 < 36) by decide, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 19)) (BitVec.ofNat 64 (4 * 3))
    have hs4_9 : s4.getReg .x9 = BitVec.ofNat 64 (32 * 36) := by
      simp only [hs4, SymState.toState_getReg, usSymRL2.res, RegFile.get, E.eval, BinOp.eval, hs3_9, bv_ofNat_add]
    have hregs4 : RegsPreserved usBodyClob s3 s4 := SymState.regsPreserved usPresRL2 s3 _
    have hmem4 : ∀ a, s4.getMem a = s3.getMem a := SymState.memEq_of_nil usMemRL2 s3 _
    have hregsAll : RegsPreserved usBodyClob s s4 :=
      (((hregs0.trans hregs1 (fun _ h => h) gb_sub_body).trans hregs2 (fun _ h => h) (fun _ h => h)).trans
        hregs3 (fun _ h => h) (fun _ h => h)).trans hregs4 (fun _ h => h) (fun _ h => h)
    have hmemAll : MemEqOutside unpackBodyRanges s s4 := fun a ha => by
      rw [hmem4 a, hmem3 a ha, hmem2 a, hmem1 a, hmem01 a]
    refine ⟨s4, 2 + k1 + 4 + 1 + 3, by omega,
      Steps.of_eq ((((hst0.trans hst1).trans hst2).trans hst3).trans hst4) (by omega) (by omega),
      hs4pc, hs4_9, hregsAll, hmemAll, fun k hk j => ?_⟩
    have hm4321 : s4.getWord32 (limbA k) = s3.getWord32 (limbA k) := by
      unfold MachineState.getWord32; simp only [hmem4]
    have hm21 : s2.getWord32 (limbA k) = s.getWord32 (limbA k) := by
      unfold MachineState.getWord32; simp only [hmem2, hmem1, hmem01]
    have hm3 : s3.getWord32 (limbA k) =
        (s2.setWord32 (limbA 35) ((s2.getReg .x12).truncate 32)).getWord32 (limbA k) := by
      unfold MachineState.getWord32; simp only [hs3, MachineState.getMem_setPC, hs3_addr]
    rw [hm4321, hm3]
    by_cases hk35 : k = 35
    · subst hk35; rw [getWord32_setWord32_eq, hs2_12]
      apply testBit_truncate32_of_getBits s0 (by decide)
      intro m hm; rw [ht1bits m hm]
      have hmem01' : MemEqOutside unpackBodyRanges s0 s1 := hmem0.trans (fun _ _ => hmem01 _)
      rw [memEq_sigBit hmem01' (by unfold S_BYTES; omega)]
    · rw [getWord32_setWord32_ne s2 _ _ _ (limbA_align (i := 35) (by decide)) (limbA_align (i := k) (by omega))
        (limbA_ne (i := k) (j := 35) (by omega) (by decide) hk35)]
      rw [hm21]
      exact hprev k (by omega) j
  | succ rem ih =>
    intro i hsum s hpc hx8 hx9 hx18 hmem0 hprev
    have hi36 : i < 36 := by omega
    have hsub0 : CodeAt image (base + BitVec.ofNat 64 (4 * 11)) usBlkRL0 := usBlkRL0_at hcode
    have hst0 : Steps image _ 2 2 _ := Steps.of_eq (symRun_reloc usSymRL0 usIndepRL0 hsub0 s hpc trivial) rfl rfl
    set s1 := usSymRL0.res.st.toState s (usSymRL0.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 11) - 0x1000#64)) with hs1
    have hs1pc : s1.pc = base + BitVec.ofNat 64 (4 * 13) := by
      simp only [hs1, SymState.toState_pc, usSymRL0.res, E.eval]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 11)) (BitVec.ofNat 64 (4 * 2))
    have hregs0 : RegsPreserved usBodyClob s s1 := SymState.regsPreserved usPresRL0 s _
    have hmem01 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil usMemRL0 s _
    obtain ⟨t1, k1, hk1, hst1, ht1pc, ht1bits, hregs1, hmem1⟩ := us_call_getBits hcode hgb 13 (by decide)
      0xf89ff0ef#32 (BitVec.ofNat 21 0x1fff88) rfl decode_jal_13 (by decide) s1 hs1pc (32 * i) 32
      (by omega) (by decide) (by decide)
      (by simp only [hs1, SymState.toState_getReg, usSymRL0.res, RegFile.get, E.eval, hx9])
      (by simp only [hs1, SymState.toState_getReg, usSymRL0.res, RegFile.get, E.eval])
    have ht1_8 : t1.getReg .x8 = BitVec.ofNat 64 i := by
      rw [hregs1 .x8 (by decide)]; simp only [hs1, SymState.toState_getReg, usSymRL0.res, RegFile.get, E.eval, hx8]
    have ht1_9 : t1.getReg .x9 = BitVec.ofNat 64 (32 * i) := by
      rw [hregs1 .x9 (by decide)]; simp only [hs1, SymState.toState_getReg, usSymRL0.res, RegFile.get, E.eval, hx9]
    have ht1_18 : t1.getReg .x18 = BitVec.ofNat 64 36 := by
      rw [hregs1 .x18 (by decide)]; simp only [hs1, SymState.toState_getReg, usSymRL0.res, RegFile.get, E.eval, hx18]
    have hsub1 : CodeAt image (base + BitVec.ofNat 64 (4 * 14)) usBlkRL1 := usBlkRL1_at hcode
    have hst2 : Steps image _ 4 4 _ := Steps.of_eq (symRun_reloc usSymRL1 usIndepRL1 hsub1 t1 ht1pc trivial) rfl rfl
    set s2 := usSymRL1.res.st.toState t1 (usSymRL1.res.pc.eval t1 + (base + BitVec.ofNat 64 (4 * 14) - 0x1000#64)) with hs2
    have hs2pc : s2.pc = base + BitVec.ofNat 64 (4 * 18) := by
      simp only [hs2, SymState.toState_pc, usSymRL1.res, E.eval]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 14)) (BitVec.ofNat 64 (4 * 4))
    have hregs2 : RegsPreserved usBodyClob t1 s2 := SymState.regsPreserved usPresRL1 t1 _
    have hmem2 : ∀ a, s2.getMem a = t1.getMem a := SymState.memEq_of_nil usMemRL1 t1 _
    have hs2_5 : s2.getReg .x5 = limbA i := by
      simp only [hs2, SymState.toState_getReg, usSymRL1.res, RegFile.get, E.eval, BinOp.eval, ht1_8]
      have h2 : (2#64 : Word).toNat % 64 = 2 := rfl
      rw [h2, bv_ofNat_shl, show (0x1600#64 : Word) = BitVec.ofNat 64 0x1600 from rfl, bv_ofNat_add]
      unfold limbA; congr 1; omega
    have hs2_12 : s2.getReg .x12 = t1.getReg .x12 := by
      simp only [hs2, SymState.toState_getReg, usSymRL1.res, RegFile.get, E.eval]
    have hsw_f : fetch image s2 = some (.base (.SW .x5 .x12 0#12)) := by
      rw [usFetch18 hcode s2 hs2pc, decode_sw_a2_t0]
    have hsw_v : accessValid (s2.getReg .x5 + signExtend12 0#12) 4 = true := by
      rw [hs2_5, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
      exact limbA_valid (by omega)
    have hst3 := Steps.of_sw hsw_f hsw_v
    set s3 := (s2.setWord32 (s2.getReg .x5 + signExtend12 0#12) ((s2.getReg .x12).truncate 32)).setPC (s2.pc + 4#64) with hs3
    have hs3_addr : s2.getReg .x5 + signExtend12 0#12 = limbA i := by
      rw [hs2_5, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
    have hs3pc : s3.pc = base + BitVec.ofNat 64 (4 * 19) := by
      simp only [hs3, hs2pc, BitVec.add_assoc]; rfl
    have hregs3 : RegsPreserved usBodyClob s2 s3 := fun r hr => by simp only [hs3, MachineState.getReg_setPC]; rfl
    have hmem3 : MemEqOutside unpackBodyRanges s2 s3 := by
      intro a ha; simp only [hs3, MachineState.getMem_setPC, hs3_addr]
      exact memEq_of_setWord32_limb (by unfold N_LIMBS SMALL_LIMBS; omega) s2 _ a ha
    have hsub2 : CodeAt image (base + BitVec.ofNat 64 (4 * 19)) usBlkRL2 := usBlkRL2_at hcode
    have hst4 : Steps image s3 3 3 _ := Steps.of_eq (symRun_reloc usSymRL2 usIndepRL2 hsub2 s3 hs3pc trivial) rfl rfl
    set s4 := usSymRL2.res.st.toState s3 (usSymRL2.res.pc.eval s3 + (base + BitVec.ofNat 64 (4 * 19) - 0x1000#64)) with hs4
    have hs3_8 : s3.getReg .x8 = BitVec.ofNat 64 i := by
      simp only [hs3, MachineState.getReg_setPC, getReg_setWord32, hs2, SymState.toState_getReg, usSymRL1.res, RegFile.get, E.eval, ht1_8]
    have hs3_9 : s3.getReg .x9 = BitVec.ofNat 64 (32 * i) := by
      simp only [hs3, MachineState.getReg_setPC, getReg_setWord32, hs2, SymState.toState_getReg, usSymRL1.res, RegFile.get, E.eval, ht1_9]
    have hs3_18 : s3.getReg .x18 = BitVec.ofNat 64 36 := by
      simp only [hs3, MachineState.getReg_setPC, getReg_setWord32, hs2, SymState.toState_getReg, usSymRL1.res, RegFile.get, E.eval, ht1_18]
    have hs4pc : s4.pc = base + BitVec.ofNat 64 (4 * 11) := by
      simp only [hs4, SymState.toState_pc, usSymRL2.res, E.eval, BinOp.eval, CmpOp.eval, hs3_8, hs3_18]
      rw [bv_ofNat_add, bv_ult_ofNat (by omega) (by decide)]
      simp only [show i + 1 < 36 by omega, decide_true, ↓reduceIte]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 19)) 0xffffffffffffffe0#64
    have hs4_8 : s4.getReg .x8 = BitVec.ofNat 64 (i + 1) := by
      simp only [hs4, SymState.toState_getReg, usSymRL2.res, RegFile.get, E.eval, BinOp.eval, hs3_8, bv_ofNat_add]
    have hs4_9 : s4.getReg .x9 = BitVec.ofNat 64 (32 * (i + 1)) := by
      simp only [hs4, SymState.toState_getReg, usSymRL2.res, RegFile.get, E.eval, BinOp.eval, hs3_9, bv_ofNat_add]
      congr 1
    have hs4_18 : s4.getReg .x18 = BitVec.ofNat 64 36 := by
      simp only [hs4, SymState.toState_getReg, usSymRL2.res, RegFile.get, E.eval, hs3_18]
    have hregs4 : RegsPreserved usBodyClob s3 s4 := SymState.regsPreserved usPresRL2 s3 _
    have hmem4 : ∀ a, s4.getMem a = s3.getMem a := SymState.memEq_of_nil usMemRL2 s3 _
    have hregsHead : RegsPreserved usBodyClob s s4 :=
      (((hregs0.trans hregs1 (fun _ h => h) gb_sub_body).trans hregs2 (fun _ h => h) (fun _ h => h)).trans
        hregs3 (fun _ h => h) (fun _ h => h)).trans hregs4 (fun _ h => h) (fun _ h => h)
    have hmemHead : MemEqOutside unpackBodyRanges s s4 := fun a ha => by
      rw [hmem4 a, hmem3 a ha, hmem2 a, hmem1 a, hmem01 a]
    have hs4_prev : ∀ k < i + 1, ∀ j, (s4.getWord32 (limbA k)).toNat.testBit j =
        (decide (j < 32) && SigBit s0 (32 * k + j)) := by
      intro k hk j
      have hm43 : s4.getWord32 (limbA k) = s3.getWord32 (limbA k) := by
        unfold MachineState.getWord32; simp only [hmem4]
      have hm21 : s2.getWord32 (limbA k) = s.getWord32 (limbA k) := by
        unfold MachineState.getWord32; simp only [hmem2, hmem1, hmem01]
      have hm3 : s3.getWord32 (limbA k) =
          (s2.setWord32 (limbA i) ((s2.getReg .x12).truncate 32)).getWord32 (limbA k) := by
        unfold MachineState.getWord32; simp only [hs3, MachineState.getMem_setPC, hs3_addr]
      rw [hm43, hm3]
      by_cases hki : k = i
      · subst hki; rw [getWord32_setWord32_eq, hs2_12]
        apply testBit_truncate32_of_getBits s0 (by decide)
        intro m hm; rw [ht1bits m hm]
        have hmem01' : MemEqOutside unpackBodyRanges s0 s1 := hmem0.trans (fun _ _ => hmem01 _)
        rw [memEq_sigBit hmem01' (by unfold S_BYTES; omega)]
      · rw [getWord32_setWord32_ne s2 _ _ _ (limbA_align (i := i) (by omega)) (limbA_align (i := k) (by omega))
          (limbA_ne (i := k) (j := i) (by omega) (by omega) hki)]
        rw [hm21]; exact hprev k (by omega) j
    obtain ⟨t, ktail, hktail, hstTail, htpc, ht9, hregsTail, hmemTail, hfin⟩ :=
      ih (i + 1) (by omega) s4 hs4pc hs4_8 hs4_9 hs4_18 (hmem0.trans hmemHead) hs4_prev
    exact ⟨t, (2 + k1 + 4 + 1 + 3) + ktail, by omega,
      Steps.of_eq (((((hst0.trans hst1).trans hst2).trans hst3).trans hst4).trans hstTail) (by omega) (by omega),
      htpc, ht9, hregsHead.trans hregsTail (fun _ h => h) (fun _ h => h), hmemHead.trans hmemTail, hfin⟩

theorem us_stage1 {image : Image} {base : Word}
    (hcode : CodeAt image base unpackSigCode)
    (hgb : CodeAt image (base - 0x44#64) getBitsCode)
    (s0 s : MachineState)
    (hpc : s.pc = base + BitVec.ofNat 64 (4 * 11))
    (hx8 : s.getReg .x8 = 0#64) (hx9 : s.getReg .x9 = 0#64) (hx18 : s.getReg .x18 = BitVec.ofNat 64 36)
    (hmem0 : MemEqOutside unpackBodyRanges s0 s) :
    ∃ t : MachineState, ∃ steps, steps ≤ 1034 ∧ Steps image s steps steps t ∧
      t.pc = base + BitVec.ofNat 64 (4 * 31) ∧
      t.getReg .x8 = 0#64 ∧
      t.getReg .x9 = BitVec.ofNat 64 1161 ∧
      t.getReg .x18 = BitVec.ofNat 64 4 ∧
      RegsPreserved usBodyClob s t ∧
      MemEqOutside unpackBodyRanges s t ∧
      ∃ ls : List Nat, ls.length = N_LIMBS ∧ FracCodec.LimbsOK ls ∧ LimbsAt t ls ∧
        FracCodec.ofLimbs ls = ((readBuffer s0 LAYOUT_SIG S_BYTES).extractLsb' 0 1161).toNat := by
  obtain ⟨u, kloop, hkloop, hloop, hupc, hu9, hregsL, hmemL, hlow⟩ :=
    us_rlimbs_loop hcode hgb s0 35 0 (by decide) s hpc hx8 hx9 hx18 hmem0 (fun _ hk => by omega)
  have hsub0 : CodeAt image (base + BitVec.ofNat 64 (4 * 22)) usBlkTop0 := usBlkTop0_at hcode
  have hst0 : Steps image _ 2 2 _ := Steps.of_eq (symRun_reloc usSymTop0 usIndepTop0 hsub0 u hupc trivial) rfl rfl
  set u1 := usSymTop0.res.st.toState u (usSymTop0.res.pc.eval u + (base + BitVec.ofNat 64 (4 * 22) - 0x1000#64)) with hu1
  have hu1pc : u1.pc = base + BitVec.ofNat 64 (4 * 24) := by
    simp only [hu1, SymState.toState_pc, usSymTop0.res, E.eval]
    exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 22)) (BitVec.ofNat 64 (4 * 2))
  have hregs0 : RegsPreserved usBodyClob u u1 := SymState.regsPreserved usPresTop0 u _
  have hmem01 : ∀ a, u1.getMem a = u.getMem a := SymState.memEq_of_nil usMemTop0 u _
  obtain ⟨t1, kt1, hkt1, hst1, ht1pc, ht1bits, hregs1, hmem1⟩ := us_call_getBits hcode hgb 24 (by decide)
    0xf5dff0ef#32 (BitVec.ofNat 21 0x1fff5c) rfl decode_jal_24 (by decide) u1 hu1pc 1152 9
    (by decide) (by decide) (by decide)
    (by simp only [hu1, SymState.toState_getReg, usSymTop0.res, RegFile.get, E.eval, hu9])
    (by simp only [hu1, SymState.toState_getReg, usSymTop0.res, RegFile.get, E.eval])
  have ht1_9 : t1.getReg .x9 = BitVec.ofNat 64 1152 := by
    rw [hregs1 .x9 (by decide)]; simp only [hu1, SymState.toState_getReg, usSymTop0.res, RegFile.get, E.eval, hu9]
  have hsub1 : CodeAt image (base + BitVec.ofNat 64 (4 * 25)) usBlkTop1 := usBlkTop1_at hcode
  have hst2 : Steps image t1 2 2 _ := Steps.of_eq (symRun_reloc usSymTop1 usIndepTop1 hsub1 t1 ht1pc trivial) rfl rfl
  set s2 := usSymTop1.res.st.toState t1 (usSymTop1.res.pc.eval t1 + (base + BitVec.ofNat 64 (4 * 25) - 0x1000#64)) with hs2
  have hs2pc : s2.pc = base + BitVec.ofNat 64 (4 * 27) := by
    simp only [hs2, SymState.toState_pc, usSymTop1.res, E.eval]
    exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 25)) (BitVec.ofNat 64 (4 * 2))
  have hregs2 : RegsPreserved usBodyClob t1 s2 := SymState.regsPreserved usPresTop1 t1 _
  have hmem2 : ∀ a, s2.getMem a = t1.getMem a := SymState.memEq_of_nil usMemTop1 t1 _
  have hs2_5 : s2.getReg .x5 = limbA 36 := by
    simp only [hs2, SymState.toState_getReg, usSymTop1.res, RegFile.get, E.eval]; rfl
  have hs2_12 : s2.getReg .x12 = t1.getReg .x12 := by
    simp only [hs2, SymState.toState_getReg, usSymTop1.res, RegFile.get, E.eval]
  have hsw_f : fetch image s2 = some (.base (.SW .x5 .x12 0#12)) := by
    rw [usFetch27 hcode s2 hs2pc, decode_sw_a2_t0]
  have hsw_v : accessValid (s2.getReg .x5 + signExtend12 0#12) 4 = true := by
    rw [hs2_5, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
    exact limbA_valid (by decide)
  have hst3 := Steps.of_sw hsw_f hsw_v
  set s3 := (s2.setWord32 (s2.getReg .x5 + signExtend12 0#12) ((s2.getReg .x12).truncate 32)).setPC (s2.pc + 4#64) with hs3
  have hs3_addr : s2.getReg .x5 + signExtend12 0#12 = limbA 36 := by
    rw [hs2_5, show signExtend12 0#12 = 0#64 from rfl, BitVec.add_zero]
  have hs3pc : s3.pc = base + BitVec.ofNat 64 (4 * 28) := by
    simp only [hs3, hs2pc, BitVec.add_assoc]; rfl
  have hregs3 : RegsPreserved usBodyClob s2 s3 := fun r hr => by simp only [hs3, MachineState.getReg_setPC]; rfl
  have hmem3 : MemEqOutside unpackBodyRanges s2 s3 := by
    intro a ha; simp only [hs3, MachineState.getMem_setPC, hs3_addr]
    exact memEq_of_setWord32_limb (by unfold N_LIMBS SMALL_LIMBS; decide) s2 _ a ha
  have hsub2 : CodeAt image (base + BitVec.ofNat 64 (4 * 28)) usBlkTop2 := usBlkTop2_at hcode
  have hst4 : Steps image s3 3 3 _ := Steps.of_eq (symRun_reloc usSymTop2 usIndepTop2 hsub2 s3 hs3pc trivial) rfl rfl
  set t := usSymTop2.res.st.toState s3 (usSymTop2.res.pc.eval s3 + (base + BitVec.ofNat 64 (4 * 28) - 0x1000#64)) with ht
  have hs3_9 : s3.getReg .x9 = BitVec.ofNat 64 1152 := by
    simp only [hs3, MachineState.getReg_setPC, getReg_setWord32, hs2, SymState.toState_getReg, usSymTop1.res, RegFile.get, E.eval, ht1_9]
  have htpc : t.pc = base + BitVec.ofNat 64 (4 * 31) := by
    simp only [ht, SymState.toState_pc, usSymTop2.res, E.eval]
    exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 28)) (BitVec.ofNat 64 (4 * 3))
  have ht8 : t.getReg .x8 = 0#64 := by simp only [ht, SymState.toState_getReg, usSymTop2.res, RegFile.get, E.eval]
  have ht9 : t.getReg .x9 = BitVec.ofNat 64 1161 := by
    simp only [ht, SymState.toState_getReg, usSymTop2.res, RegFile.get, E.eval, BinOp.eval, hs3_9, bv_ofNat_add]
  have ht18 : t.getReg .x18 = BitVec.ofNat 64 4 := by
    simp only [ht, SymState.toState_getReg, usSymTop2.res, RegFile.get, E.eval]
  have hregs4 : RegsPreserved usBodyClob s3 t := SymState.regsPreserved usPresTop2 s3 _
  have hmem4 : ∀ a, t.getMem a = s3.getMem a := SymState.memEq_of_nil usMemTop2 s3 _
  have hregsAll : RegsPreserved usBodyClob s t :=
    ((((hregsL.trans hregs0 (fun _ h => h) (fun _ h => h)).trans hregs1 (fun _ h => h) gb_sub_body).trans
      hregs2 (fun _ h => h) (fun _ h => h)).trans hregs3 (fun _ h => h) (fun _ h => h)).trans
      hregs4 (fun _ h => h) (fun _ h => h)
  have hmemAll : MemEqOutside unpackBodyRanges s t := fun a ha => by
    rw [hmem4 a, hmem3 a ha, hmem2 a, hmem1 a, hmem01 a, hmemL a ha]
  let ls : List Nat := List.ofFn fun i : Fin N_LIMBS => (t.getWord32 (limbA i.val)).toNat
  have hlen : ls.length = N_LIMBS := by simp [ls]
  have hok : FracCodec.LimbsOK ls := by
    intro x hx; obtain ⟨idx, _, rfl⟩ := List.getElem_of_mem hx
    simp only [ls, List.getElem_ofFn]; exact lt_of_lt_of_eq (t.getWord32 _).isLt (by decide)
  have hlimbs : LimbsAt t ls := fun i hi => by
    simp [ls, List.getD_eq_getElem?_getD, hi]
  have ht_low : ∀ i < 36, ∀ j, (ls.getD i 0).testBit j = (decide (j < 32) && SigBit s0 (32 * i + j)) := by
    intro i hi j
    have hm43 : t.getWord32 (limbA i) = s3.getWord32 (limbA i) := by
      unfold MachineState.getWord32; simp only [hmem4]
    have hm21 : s2.getWord32 (limbA i) = u.getWord32 (limbA i) := by
      unfold MachineState.getWord32; simp only [hmem2, hmem1, hmem01]
    have hm3 : s3.getWord32 (limbA i) =
        (s2.setWord32 (limbA 36) ((s2.getReg .x12).truncate 32)).getWord32 (limbA i) := by
      unfold MachineState.getWord32; simp only [hs3, MachineState.getMem_setPC, hs3_addr]
    rw [← hlimbs i (by unfold N_LIMBS SMALL_LIMBS; omega), hm43, hm3,
      getWord32_setWord32_ne s2 _ _ _ (limbA_align (i := 36) (by decide)) (limbA_align (i := i) (by omega))
        (limbA_ne (i := i) (j := 36) (by omega) (by decide) (by omega)),
      hm21]
    exact hlow i hi j
  have ht_top : ∀ j, (ls.getD 36 0).testBit j = (decide (j < 9) && SigBit s0 (1152 + j)) := by
    intro j
    have hm43 : t.getWord32 (limbA 36) = s3.getWord32 (limbA 36) := by
      unfold MachineState.getWord32; simp only [hmem4]
    have hm3 : s3.getWord32 (limbA 36) =
        (s2.setWord32 (limbA 36) ((s2.getReg .x12).truncate 32)).getWord32 (limbA 36) := by
      unfold MachineState.getWord32; simp only [hs3, MachineState.getMem_setPC, hs3_addr]
    rw [← hlimbs 36 (by unfold N_LIMBS SMALL_LIMBS; decide), hm43, hm3, getWord32_setWord32_eq, hs2_12]
    apply testBit_truncate32_of_getBits s0 (by decide)
    intro m hm; rw [ht1bits m hm]
    have hmem01' : MemEqOutside unpackBodyRanges s0 u1 := (hmem0.trans hmemL).trans (fun _ _ => hmem01 _)
    rw [memEq_sigBit hmem01' (by unfold S_BYTES; omega)]
  exact ⟨t, kloop + 2 + kt1 + 2 + 1 + 3, by omega,
    Steps.of_eq (((((hloop.trans hst0).trans hst1).trans hst2).trans hst3).trans hst4) (by omega) (by omega),
    htpc, ht8, ht9, ht18, hregsAll, hmemAll, ls, hlen, hok, hlimbs,
    ofLimbs_small_eq hlen hok ht_low ht_top⟩

/-! ### Stage 2 (`us_ctr`): pop `4` HT counters into `ADDR_CTRS` -/

theorem getD_decode_split (rs₁ : List Nat) (r : Nat) (rs₂ : List Nat)
    (hrs₁ : ∀ x ∈ rs₁, 0 < x) (v : Nat) :
    (FracCodec.decode (rs₁ ++ r :: rs₂) v).getD rs₁.length 0 = (v / rs₁.prod) % r := by
  rw [decode_append rs₁ (r :: rs₂) hrs₁ v, FracCodec.decode_cons]
  have hlen : (FracCodec.decode rs₁ v).length = rs₁.length := by
    induction rs₁ generalizing v with
    | nil => rfl
    | cons _ _ ih => rw [FracCodec.decode_cons, List.length_cons, ih (fun x hx => hrs₁ x (by simp [hx])), List.length_cons]
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hlen, Nat.sub_self]
  simp

theorem decode_smallRadices_take (n : Nat) :
    ∀ x ∈ smallRadices.take n, 0 < x := by
  intro x hx; exact smallRadices_pos x (List.mem_of_mem_take hx)

theorem ctr_addr_toNat {l : Nat} (hl : l < 4) :
    ((BitVec.ofNat 64 l <<< 3) + 0x1340#64).toNat = 0x1340 + 8 * l := by
  rw [BitVec.toNat_add, bv_ofNat_shl, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

theorem memEq_of_sd_ctrs {l : Nat} (hl : l < 4) (_s : MachineState) (_v : Word) :
    ∀ wa : Word, (∀ rng ∈ unpackBodyRanges, wa.toNat < rng.1 ∨ rng.2 ≤ wa.toNat) →
      wa ≠ (BitVec.ofNat 64 l <<< 3) + 0x1340#64 := by
  intro wa hwa heq
  have h1 := hwa (0x1340, 0x1380) (by simp [unpackBodyRanges])
  rw [heq, ctr_addr_toNat hl] at h1; omega

theorem smallRadices_len : smallRadices.length = 181 := by
  rw [smallRadices_split]
  simp only [List.length_append, List.length_cons, List.length_nil, List.length_replicate]

theorem smallRadices_getElem_ctr {l : Nat} (hl : l < 4) :
    smallRadices[l]'(by rw [smallRadices_len]; omega) = htMaxCtr l := by
  simp only [smallRadices_split, List.append_assoc]
  rw [List.getElem_append_left (by simp only [List.length_cons, List.length_nil]; omega)]
  have hl' : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by omega
  rcases hl' with rfl | rfl | rfl | rfl <;> rfl

theorem smallRadices_getElem_s1 {i : Nat} (hi4 : 4 ≤ i) (hi9 : i < 9) :
    smallRadices[i]'(by rw [smallRadices_len]; omega) = 141 := by
  simp only [smallRadices_split, List.append_assoc]
  rw [List.getElem_append_right (by simp only [List.length_cons, List.length_nil]; omega)]
  simp only [show ([htMaxCtr 0, htMaxCtr 1, htMaxCtr 2, htMaxCtr 3] : List Nat).length = 4 from rfl]
  by_cases h : i - 4 < 4
  · rw [List.getElem_append_left (by simp only [List.length_replicate]; exact h), List.getElem_replicate]
  · have heq : i - 4 = 4 := by omega
    rw [List.getElem_append_right (by simp only [List.length_replicate]; omega)]
    simp only [List.length_replicate, heq, Nat.sub_self, List.cons_append, List.getElem_cons_zero]

theorem smallRadices_getElem_hi {i : Nat} (hi9 : 9 ≤ i) (hi181 : i < 181) :
    smallRadices[i]'(by rw [smallRadices_len]; omega) = 67 := by
  simp only [smallRadices_split, List.append_assoc]
  rw [List.getElem_append_right (by simp only [List.length_cons, List.length_nil]; omega)]
  simp only [show ([htMaxCtr 0, htMaxCtr 1, htMaxCtr 2, htMaxCtr 3] : List Nat).length = 4 from rfl]
  rw [List.getElem_append_right (by simp only [List.length_replicate]; omega)]
  simp only [List.length_replicate]
  rw [List.getElem_append_right (by simp only [List.length_singleton]; omega)]
  simp only [List.length_singleton]
  by_cases h : i - 4 - 4 - 1 < 34 * 5
  · rw [List.getElem_append_left (by simp only [List.length_replicate]; exact h), List.getElem_replicate]
  · rw [List.getElem_append_right (by simp only [List.length_replicate]; omega)]
    simp only [List.length_replicate]
    have hidx : i - 4 - 4 - 1 - 34 * 5 = 0 ∨ i - 4 - 4 - 1 - 34 * 5 = 1 := by omega
    rcases hidx with heq | heq <;> (simp only [heq]; rfl)

theorem getD_decode_smallRadices {i : Nat} (hi : i < 181) (v : Nat) :
    (FracCodec.decode smallRadices v).getD i 0 =
      (v / (smallRadices.take i).prod) % smallRadices[i]'(by rw [smallRadices_len]; omega) := by
  have hlen : i < smallRadices.length := by rw [smallRadices_len]; omega
  have hsplit : smallRadices = smallRadices.take i ++ smallRadices[i]'hlen :: smallRadices.drop (i + 1) := by
    rw [List.cons_getElem_drop_succ, List.take_append_drop]
  have htake : (smallRadices.take i).length = i := List.length_take_of_le (by omega)
  conv_lhs => rw [hsplit]
  simpa [htake] using getD_decode_split (smallRadices.take i) (smallRadices[i]'hlen)
    (smallRadices.drop (i + 1)) (decode_smallRadices_take i) v

theorem smallRadices_take_prod_succ {i : Nat} (hi : i < 181) :
    (smallRadices.take (i + 1)).prod =
      (smallRadices.take i).prod * smallRadices[i]'(by rw [smallRadices_len]; omega) := by
  have hlen : i < smallRadices.length := by rw [smallRadices_len]; omega
  rw [List.take_succ_eq_append_getElem hlen, List.prod_append, List.prod_singleton]

theorem smallRadices_take_prod_add (i m : Nat) (him : i + m ≤ 181)
    {r : Nat} (hr : ∀ j (hj : j < m), smallRadices[i + j]'(by rw [smallRadices_len]; omega) = r) :
    (smallRadices.take (i + m)).prod = (smallRadices.take i).prod * r ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [← Nat.add_assoc, smallRadices_take_prod_succ (by omega), ih (by omega) (fun j hj => hr j (by omega)),
      hr m (by omega), pow_succ, Nat.mul_assoc]

theorem mod_pow_div_pow_mod (v r m j : Nat) (_hr : 0 < r) (hj : j < m) :
    ((v % r ^ m) / r ^ j) % r = (v / r ^ j) % r := by
  have h1 := congrArg (fun l : List Nat => l.getD j 0) (decode_mod_prod (List.replicate m r) v)
  rw [List.prod_replicate, decode_pow_chunk r m, decode_pow_chunk r m] at h1
  simpa [List.getD_eq_getElem?_getD, hj] using h1

theorem htMaxCtr_bounds {l : Nat} (hl : l < 4) : 0 < htMaxCtr l ∧ htMaxCtr l ≤ 2 ^ 32 := by
  rcases (show l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 by omega) with rfl | rfl | rfl | rfl <;> decide

theorem ctr_ro_addr {l : Nat} (hl : l < 4) :
    (BitVec.ofNat 64 l <<< 6) + 0xffff20#64 = RODATA_BASE + BitVec.ofNat 64 (400 + 64 * l + 32) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, bv_ofNat_shl, BitVec.toNat_ofNat,
    roData_addr_toNat _ (by unfold RODATA_LEN; omega)]
  unfold RODATA_LO; simp; omega

theorem ctr_ro_valid {l : Nat} (hl : l < 4) :
    accessValid (RODATA_BASE + BitVec.ofNat 64 (400 + 64 * l + 32)) 8 = true :=
  accessValid_of_nat _ 8
    (by rw [roData_addr_toNat _ (by unfold RODATA_LEN; omega)]; unfold RODATA_LO MEMORY_BYTES; omega)
    (by rw [roData_addr_toNat _ (by unfold RODATA_LEN; omega)]; unfold RODATA_LO; omega)

theorem ctr_out_addr {l : Nat} (_hl : l < 4) :
    (BitVec.ofNat 64 l <<< 3) + 0x1340#64 = ADDR_CTRS + BitVec.ofNat 64 (8 * l) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, bv_ofNat_shl, BitVec.toNat_add, ADDR_CTRS]
  simp; omega

theorem ctr_out_valid {l : Nat} (hl : l < 4) :
    accessValid (ADDR_CTRS + BitVec.ofNat 64 (8 * l)) 8 = true :=
  accessValid_of_nat _ 8
    (by rw [ADDR_CTRS, BitVec.toNat_add]; unfold MEMORY_BYTES; simp; omega)
    (by rw [ADDR_CTRS, BitVec.toNat_add]; simp)

theorem us_ctr_loop {image : Image} {base : Word}
    (hcode : CodeAt image base unpackSigCode)
    (hdm : CodeAt image (base - 0x80#64) divModLimbsCode)
    (smallVal : Nat) :
    ∀ (rem l : Nat) (_hsum : l + (rem + 1) = 4) (ls : List Nat) (s : MachineState),
      s.pc = base + BitVec.ofNat 64 (4 * 31) →
      s.getReg .x8 = BitVec.ofNat 64 l →
      s.getReg .x9 = BitVec.ofNat 64 1161 →
      s.getReg .x18 = BitVec.ofNat 64 4 →
      RoDataAt s →
      ls.length = N_LIMBS →
      FracCodec.LimbsOK ls →
      LimbsAt s ls →
      FracCodec.ofLimbs ls = smallVal / (smallRadices.take l).prod →
      (∀ k < l, s.getMem (ADDR_CTRS + BitVec.ofNat 64 (8 * k)) =
        BitVec.ofNat 64 ((FracCodec.decode smallRadices smallVal).getD k 0)) →
      ∃ t : MachineState, ∃ ls', Steps image s (316 * (rem + 1)) (538 * (rem + 1)) t ∧
        t.pc = base + BitVec.ofNat 64 (4 * 44) ∧
        t.getReg .x9 = BitVec.ofNat 64 1161 ∧
        ls'.length = N_LIMBS ∧ FracCodec.LimbsOK ls' ∧ LimbsAt t ls' ∧
        FracCodec.ofLimbs ls' = smallVal / (smallRadices.take 4).prod ∧
        (∀ k < 4, t.getMem (ADDR_CTRS + BitVec.ofNat 64 (8 * k)) =
          BitVec.ofNat 64 ((FracCodec.decode smallRadices smallVal).getD k 0)) ∧
        RegsPreserved usBodyClob s t ∧
        MemEqOutside unpackBodyRanges s t := by
  intro rem
  induction rem with
  | zero =>
    intro l hsum ls s hpc hx8 hx9 hx18 hro hlen hok hlimbs hof hprev
    have hl : l = 3 := by omega
    subst hl
    have h6 : (6#64 : Word).toNat % 64 = 6 := rfl
    have h3 : (3#64 : Word).toNat % 64 = 3 := rfl
    have hsub0 : CodeAt image (base + BitVec.ofNat 64 (4 * 31)) usBlkCtr0 := usBlkCtr0_at hcode
    have hobl0 : usSymCtr0.res.obligs s := by
      simp only [Result.obligs, usSymCtr0.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hx8, h6]
      rw [ctr_ro_addr (by decide : 3 < 4)]
      exact ctr_ro_valid (l := 3) (by decide)
    have hst0 : Steps image _ 5 5 _ := Steps.of_eq (symRun_reloc usSymCtr0 usIndepCtr0 hsub0 s hpc hobl0) rfl rfl
    set s1 := usSymCtr0.res.st.toState s (usSymCtr0.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 31) - 0x1000#64)) with hs1
    have hs1pc : s1.pc = base + BitVec.ofNat 64 (4 * 36) := by
      simp only [hs1, SymState.toState_pc, usSymCtr0.res, E.eval]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 31)) (BitVec.ofNat 64 (4 * 5))
    have hs1_10 : s1.getReg .x10 = BitVec.ofNat 64 (htMaxCtr 3) := by
      simp only [hs1, SymState.toState_getReg, usSymCtr0.res, RegFile.get, E.eval, BinOp.eval, hx8, h6]
      rw [ctr_ro_addr (by decide : 3 < 4)]
      exact roData_htMaxCtr hro ⟨3, by decide⟩
    have hregs0 : RegsPreserved usBodyClob s s1 := SymState.regsPreserved usPresCtr0 s _
    have hmem01 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil usMemCtr0 s _
    have hs1_limbs : LimbsAt s1 ls := fun i hi => by
      have := hlimbs i hi; unfold MachineState.getWord32; simp only [hmem01]; exact this
    have hD := htMaxCtr_bounds (by decide : 3 < 4)
    obtain ⟨t1, hst1, ht1pc, ht1_limbs, ht1_10, hregs1, hmem1⟩ :=
      us_call_divModLimbs hcode hdm 36 (by decide) 0xef1ff0ef#32 (BitVec.ofNat 21 0x1ffef0)
        rfl decode_jal_36 (by decide) s1 hs1pc (htMaxCtr 3) hD.1 hD.2 ls hlen hok hs1_limbs hs1_10
    have hqr := FracCodec.divModLimbs32_spec hD.1 ls
    have hok' := (FracCodec.divModLimbs32_ok hD.1 hD.2 hok).1
    have hlen' : (FracCodec.divModLimbs32 (htMaxCtr 3) ls).1.length = N_LIMBS := by simp [hlen]
    have ht1_8 : t1.getReg .x8 = BitVec.ofNat 64 3 := by
      rw [hregs1 .x8 (by decide)]
      simp only [hs1, SymState.toState_getReg, usSymCtr0.res, RegFile.get, E.eval, hx8]
    have ht1_9 : t1.getReg .x9 = BitVec.ofNat 64 1161 := by
      rw [hregs1 .x9 (by decide)]
      simp only [hs1, SymState.toState_getReg, usSymCtr0.res, RegFile.get, E.eval, hx9]
    have ht1_18 : t1.getReg .x18 = BitVec.ofNat 64 4 := by
      rw [hregs1 .x18 (by decide)]
      simp only [hs1, SymState.toState_getReg, usSymCtr0.res, RegFile.get, E.eval, hx18]
    have hsub1 : CodeAt image (base + BitVec.ofNat 64 (4 * 37)) usBlkCtr1 := usBlkCtr1_at hcode
    have hobl1 : usSymCtr1.res.obligs t1 := by
      simp only [Result.obligs, usSymCtr1.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, ht1_8, h3]
      rw [ctr_out_addr (by decide : 3 < 4)]
      exact ctr_out_valid (l := 3) (by decide)
    have hst2 : Steps image _ 7 7 _ := Steps.of_eq (symRun_reloc usSymCtr1 usIndepCtr1 hsub1 t1 ht1pc hobl1) rfl rfl
    set t := usSymCtr1.res.st.toState t1 (usSymCtr1.res.pc.eval t1 + (base + BitVec.ofNat 64 (4 * 37) - 0x1000#64)) with ht
    have htpc : t.pc = base + BitVec.ofNat 64 (4 * 44) := by
      simp only [ht, SymState.toState_pc, usSymCtr1.res, E.eval, BinOp.eval, CmpOp.eval, ht1_8, ht1_18]
      rw [bv_ofNat_add, bv_ult_ofNat (by decide) (by decide)]
      simp only [show ¬ (3 + 1 < 4) by decide, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 37)) (BitVec.ofNat 64 (4 * 7))
    have ht9 : t.getReg .x9 = BitVec.ofNat 64 1161 := by
      simp only [ht, SymState.toState_getReg, usSymCtr1.res, RegFile.get, E.eval, ht1_9]
    have hregs2 : RegsPreserved usBodyClob t1 t := SymState.regsPreserved usPresCtr1 t1 _
    have hmem2 : MemEqOutside unpackBodyRanges t1 t := SymState.memEqOutside t1 _ (by
      intro kv hkv addr had
      simp only [usSymCtr1.res, List.mem_singleton] at hkv
      subst hkv; simp only [Addr.eval, E.eval, BinOp.eval, ht1_8, h3]
      exact memEq_of_sd_ctrs (by decide : 3 < 4) t1 0#64 addr had)
    have hne : ∀ a b : Word, a.toNat ≠ b.toNat → a ≠ b := fun _ _ h he => h (congrArg BitVec.toNat he)
    have hmem_limbs : ∀ wa : Word, 0x1600 ≤ wa.toNat → wa.toNat < 0x1700 → t.getMem wa = t1.getMem wa := fun wa hlo hhi => by
      simp only [ht, SymState.toState_getMem, usSymCtr1.res, memEval, Addr.eval, E.eval, BinOp.eval, ht1_8, h3]
      rw [if_neg (hne wa ((BitVec.ofNat 64 3 <<< 3) + 0x1340#64) (by rw [ctr_addr_toNat (by decide : 3 < 4)]; omega))]
    have ht_limbs : LimbsAt t (FracCodec.divModLimbs32 (htMaxCtr 3) ls).1 := fun i hi => by
      have := ht1_limbs i hi
      have hi' : i < N_LIMBS := hlen' ▸ hi
      unfold N_LIMBS SMALL_LIMBS at hi'
      unfold MachineState.getWord32
      rw [hmem_limbs _
        (by rw [alignToDword_toNat, limbA_toNat (by omega)]; omega)
        (by rw [alignToDword_toNat, limbA_toNat (by omega)]; omega)]
      exact this
    have hof' : FracCodec.ofLimbs (FracCodec.divModLimbs32 (htMaxCtr 3) ls).1 = smallVal / (smallRadices.take 4).prod := by
      rw [hqr.1, hof, Nat.div_div_eq_div_mul, ← smallRadices_getElem_ctr (by decide : 3 < 4),
        ← smallRadices_take_prod_succ (i := 3) (by decide)]
    have hctrs : ∀ k < 4, t.getMem (ADDR_CTRS + BitVec.ofNat 64 (8 * k)) =
        BitVec.ofNat 64 ((FracCodec.decode smallRadices smallVal).getD k 0) := by
      intro k hk
      simp only [ht, SymState.toState_getMem, usSymCtr1.res, memEval, Addr.eval, E.eval, BinOp.eval, ht1_8, h3]
      rw [ctr_out_addr (by decide : 3 < 4)]
      by_cases hk3 : k = 3
      · subst hk3
        rw [if_pos rfl, ht1_10, hqr.2, hof, getD_decode_smallRadices (by decide : 3 < 181),
          smallRadices_getElem_ctr (by decide)]
      · have hne_k : ADDR_CTRS + BitVec.ofNat 64 (8 * k) ≠ ADDR_CTRS + BitVec.ofNat 64 (8 * 3) := by
          rw [← ctr_out_addr hk, ← ctr_out_addr (by decide : 3 < 4)]
          exact hne _ _ (by rw [ctr_addr_toNat hk, ctr_addr_toNat (by decide : 3 < 4)]; omega)
        rw [if_neg hne_k]
        have hmem1_k : t1.getMem (ADDR_CTRS + BitVec.ofNat 64 (8 * k)) = s1.getMem (ADDR_CTRS + BitVec.ofNat 64 (8 * k)) := by
          apply hmem1; rw [← ctr_out_addr hk, ctr_addr_toNat hk]; omega
        rw [hmem1_k, hmem01 _]
        exact hprev k (by omega)
    have hmem01' : MemEqOutside unpackBodyRanges s s1 := fun a _ => hmem01 a
    have hmemAll : MemEqOutside unpackBodyRanges s t :=
      (hmem01'.trans (memEq_rest_to_body (memEq_of_limbs hmem1))).trans hmem2
    exact ⟨t, (FracCodec.divModLimbs32 (htMaxCtr 3) ls).1,
      Steps.of_eq ((hst0.trans hst1).trans hst2) (by omega) (by omega),
      htpc, ht9, hlen', hok', ht_limbs, hof', hctrs,
      (hregs0.trans hregs1 (fun _ h => h) dm_sub_body).trans hregs2 (fun _ h => h) (fun _ h => h),
      hmemAll⟩
  | succ rem ih =>
    intro l hsum ls s hpc hx8 hx9 hx18 hro hlen hok hlimbs hof hprev
    have hl4 : l < 4 := by omega
    have h6 : (6#64 : Word).toNat % 64 = 6 := rfl
    have h3 : (3#64 : Word).toNat % 64 = 3 := rfl
    have hsub0 : CodeAt image (base + BitVec.ofNat 64 (4 * 31)) usBlkCtr0 := usBlkCtr0_at hcode
    have hobl0 : usSymCtr0.res.obligs s := by
      simp only [Result.obligs, usSymCtr0.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, hx8, h6]
      rw [ctr_ro_addr hl4]
      exact ctr_ro_valid (l := l) hl4
    have hst0 : Steps image _ 5 5 _ := Steps.of_eq (symRun_reloc usSymCtr0 usIndepCtr0 hsub0 s hpc hobl0) rfl rfl
    set s1 := usSymCtr0.res.st.toState s (usSymCtr0.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 31) - 0x1000#64)) with hs1
    have hs1pc : s1.pc = base + BitVec.ofNat 64 (4 * 36) := by
      simp only [hs1, SymState.toState_pc, usSymCtr0.res, E.eval]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 31)) (BitVec.ofNat 64 (4 * 5))
    have hs1_10 : s1.getReg .x10 = BitVec.ofNat 64 (htMaxCtr l) := by
      simp only [hs1, SymState.toState_getReg, usSymCtr0.res, RegFile.get, E.eval, BinOp.eval, hx8, h6]
      rw [ctr_ro_addr hl4]
      exact roData_htMaxCtr hro ⟨l, hl4⟩
    have hregs0 : RegsPreserved usBodyClob s s1 := SymState.regsPreserved usPresCtr0 s _
    have hmem01 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil usMemCtr0 s _
    have hs1_limbs : LimbsAt s1 ls := fun i hi => by
      have := hlimbs i hi; unfold MachineState.getWord32; simp only [hmem01]; exact this
    have hD := htMaxCtr_bounds hl4
    obtain ⟨t1, hst1, ht1pc, ht1_limbs, ht1_10, hregs1, hmem1⟩ :=
      us_call_divModLimbs hcode hdm 36 (by decide) 0xef1ff0ef#32 (BitVec.ofNat 21 0x1ffef0)
        rfl decode_jal_36 (by decide) s1 hs1pc (htMaxCtr l) hD.1 hD.2 ls hlen hok hs1_limbs hs1_10
    have hqr := FracCodec.divModLimbs32_spec hD.1 ls
    have hok' := (FracCodec.divModLimbs32_ok hD.1 hD.2 hok).1
    have hlen' : (FracCodec.divModLimbs32 (htMaxCtr l) ls).1.length = N_LIMBS := by simp [hlen]
    have ht1_8 : t1.getReg .x8 = BitVec.ofNat 64 l := by
      rw [hregs1 .x8 (by decide)]
      simp only [hs1, SymState.toState_getReg, usSymCtr0.res, RegFile.get, E.eval, hx8]
    have ht1_9 : t1.getReg .x9 = BitVec.ofNat 64 1161 := by
      rw [hregs1 .x9 (by decide)]
      simp only [hs1, SymState.toState_getReg, usSymCtr0.res, RegFile.get, E.eval, hx9]
    have ht1_18 : t1.getReg .x18 = BitVec.ofNat 64 4 := by
      rw [hregs1 .x18 (by decide)]
      simp only [hs1, SymState.toState_getReg, usSymCtr0.res, RegFile.get, E.eval, hx18]
    have hsub1 : CodeAt image (base + BitVec.ofNat 64 (4 * 37)) usBlkCtr1 := usBlkCtr1_at hcode
    have hobl1 : usSymCtr1.res.obligs t1 := by
      simp only [Result.obligs, usSymCtr1.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval, ht1_8, h3]
      rw [ctr_out_addr hl4]
      exact ctr_out_valid (l := l) hl4
    have hst2 : Steps image _ 7 7 _ := Steps.of_eq (symRun_reloc usSymCtr1 usIndepCtr1 hsub1 t1 ht1pc hobl1) rfl rfl
    set s2 := usSymCtr1.res.st.toState t1 (usSymCtr1.res.pc.eval t1 + (base + BitVec.ofNat 64 (4 * 37) - 0x1000#64)) with hs2
    have hs2pc : s2.pc = base + BitVec.ofNat 64 (4 * 31) := by
      simp only [hs2, SymState.toState_pc, usSymCtr1.res, E.eval, BinOp.eval, CmpOp.eval, ht1_8, ht1_18]
      rw [bv_ofNat_add, bv_ult_ofNat (by omega) (by decide)]
      simp only [show l + 1 < 4 by omega, decide_true, ↓reduceIte]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 37)) 0xffffffffffffffe8#64
    have hs2_8 : s2.getReg .x8 = BitVec.ofNat 64 (l + 1) := by
      simp only [hs2, SymState.toState_getReg, usSymCtr1.res, RegFile.get, E.eval, BinOp.eval, ht1_8, bv_ofNat_add]
    have hs2_9 : s2.getReg .x9 = BitVec.ofNat 64 1161 := by
      simp only [hs2, SymState.toState_getReg, usSymCtr1.res, RegFile.get, E.eval, ht1_9]
    have hs2_18 : s2.getReg .x18 = BitVec.ofNat 64 4 := by
      simp only [hs2, SymState.toState_getReg, usSymCtr1.res, RegFile.get, E.eval, ht1_18]
    have hregs2 : RegsPreserved usBodyClob t1 s2 := SymState.regsPreserved usPresCtr1 t1 _
    have hmem2 : MemEqOutside unpackBodyRanges t1 s2 := SymState.memEqOutside t1 _ (by
      intro kv hkv addr had
      simp only [usSymCtr1.res, List.mem_singleton] at hkv
      subst hkv; simp only [Addr.eval, E.eval, BinOp.eval, ht1_8, h3]
      exact memEq_of_sd_ctrs hl4 t1 0#64 addr had)
    have hmem01' : MemEqOutside unpackBodyRanges s s1 := fun a _ => hmem01 a
    have hmemHead : MemEqOutside unpackBodyRanges s s2 :=
      (hmem01'.trans (memEq_rest_to_body (memEq_of_limbs hmem1))).trans hmem2
    have hne : ∀ a b : Word, a.toNat ≠ b.toNat → a ≠ b := fun _ _ h he => h (congrArg BitVec.toNat he)
    have hmem_limbs : ∀ wa : Word, 0x1600 ≤ wa.toNat → wa.toNat < 0x1700 → s2.getMem wa = t1.getMem wa := fun wa hlo hhi => by
      simp only [hs2, SymState.toState_getMem, usSymCtr1.res, memEval, Addr.eval, E.eval, BinOp.eval, ht1_8, h3]
      rw [if_neg (hne wa ((BitVec.ofNat 64 l <<< 3) + 0x1340#64) (by rw [ctr_addr_toNat hl4]; omega))]
    have hs2_limbs : LimbsAt s2 (FracCodec.divModLimbs32 (htMaxCtr l) ls).1 := fun i hi => by
      have := ht1_limbs i hi
      have hi' : i < N_LIMBS := hlen' ▸ hi
      unfold N_LIMBS SMALL_LIMBS at hi'
      unfold MachineState.getWord32
      rw [hmem_limbs _
        (by rw [alignToDword_toNat, limbA_toNat (by omega)]; omega)
        (by rw [alignToDword_toNat, limbA_toNat (by omega)]; omega)]
      exact this
    have hof' : FracCodec.ofLimbs (FracCodec.divModLimbs32 (htMaxCtr l) ls).1 = smallVal / (smallRadices.take (l + 1)).prod := by
      rw [hqr.1, hof, Nat.div_div_eq_div_mul, ← smallRadices_getElem_ctr hl4,
        ← smallRadices_take_prod_succ (by omega : l < 181)]
    have hctrs : ∀ k < l + 1, s2.getMem (ADDR_CTRS + BitVec.ofNat 64 (8 * k)) =
        BitVec.ofNat 64 ((FracCodec.decode smallRadices smallVal).getD k 0) := by
      intro k hk
      simp only [hs2, SymState.toState_getMem, usSymCtr1.res, memEval, Addr.eval, E.eval, BinOp.eval, ht1_8, h3]
      rw [ctr_out_addr hl4]
      by_cases hkl : k = l
      · subst hkl
        rw [if_pos rfl, ht1_10, hqr.2, hof, getD_decode_smallRadices (by omega),
          smallRadices_getElem_ctr hl4]
      · have hne_k : ADDR_CTRS + BitVec.ofNat 64 (8 * k) ≠ ADDR_CTRS + BitVec.ofNat 64 (8 * l) := by
          rw [← ctr_out_addr (by omega : k < 4), ← ctr_out_addr hl4]
          exact hne _ _ (by rw [ctr_addr_toNat (by omega : k < 4), ctr_addr_toNat hl4]; omega)
        rw [if_neg hne_k]
        have hmem1_k : t1.getMem (ADDR_CTRS + BitVec.ofNat 64 (8 * k)) = s1.getMem (ADDR_CTRS + BitVec.ofNat 64 (8 * k)) := by
          apply hmem1; rw [← ctr_out_addr (by omega : k < 4), ctr_addr_toNat (by omega : k < 4)]; omega
        rw [hmem1_k, hmem01 _]
        exact hprev k (by omega)
    obtain ⟨t, ls', htail, htpc, ht9, hlen_t, hok_t, ht_limbs, ht_of, ht_ctrs, hregsTail, hmemTail⟩ :=
      ih (l + 1) (by omega) _ s2 hs2pc hs2_8 hs2_9 hs2_18 (memEq_roData hmemHead hro)
        hlen' hok' hs2_limbs hof' hctrs
    exact ⟨t, ls', Steps.of_eq (((hst0.trans hst1).trans hst2).trans htail) (by omega) (by omega),
      htpc, ht9, hlen_t, hok_t, ht_limbs, ht_of, ht_ctrs,
      ((hregs0.trans hregs1 (fun _ h => h) dm_sub_body).trans hregs2 (fun _ h => h) (fun _ h => h)).trans
        hregsTail (fun _ h => h) (fun _ h => h),
      hmemHead.trans hmemTail⟩


end ShrincsGolfCandidate.Cubic3S.Machine.SigUnpack
