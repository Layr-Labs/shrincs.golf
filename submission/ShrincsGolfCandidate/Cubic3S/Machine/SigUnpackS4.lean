import ShrincsGolfCandidate.Lib.FracCodec
import ShrincsGolfCandidate.Cubic3S.Params
import ShrincsGolfCandidate.Cubic3S.Wire
import ShrincsGolfCandidate.Cubic3S.Machine.Base
import ShrincsGolfCandidate.Cubic3S.Machine.StepMem
import ShrincsGolfCandidate.Cubic3S.Machine.SigMem
import ShrincsGolfCandidate.Cubic3S.Machine.SigUnpackS3

/-!
# `Cubic3S` signature unpacking: stage 4 (`us_fchunk` / `us_frem`) (`SigUnpackS4.lean`)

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

/-! ### Stage 4 (`us_fchunk` + `us_frem`): `172` `hi` digits into `NARR[5..176]+16` -/

theorem us_fin_loop {image : Image} {base : Word}
    (hcode : CodeAt image base unpackSigCode)
    (smallVal c : Nat) (hc : c < 34) :
    ∀ (rem j : Nat) (_hsum : j + (rem + 1) = 5) (v_cur : Nat) (_hv : v_cur < 67 ^ (rem + 1)) (s : MachineState),
      s.pc = base + BitVec.ofNat 64 (4 * 79) →
      s.getReg .x8 = BitVec.ofNat 64 c →
      s.getReg .x9 = BitVec.ofNat 64 1161 →
      s.getReg .x18 = BitVec.ofNat 64 j →
      s.getReg .x19 = BitVec.ofNat 64 v_cur →
      s.getReg .x20 = BitVec.ofNat 64 67 →
      (∀ m < rem + 1, (v_cur / 67 ^ m) % 67 =
        (FracCodec.decode smallRadices smallVal).getD (9 + 5 * c + j + m) 0) →
      (∀ k < j, s.getMem (narrAddr (5 + 5 * c + k) + 16#64) =
        BitVec.ofNat 64 ((FracCodec.decode smallRadices smallVal).getD (9 + 5 * c + k) 0)) →
      ∃ t : MachineState, Steps image s (13 * (rem + 1)) (22 * (rem + 1)) t ∧
        t.pc = base + BitVec.ofNat 64 (4 * 92) ∧
        t.getReg .x8 = BitVec.ofNat 64 c ∧
        t.getReg .x9 = BitVec.ofNat 64 1161 ∧
        t.getReg .x20 = BitVec.ofNat 64 67 ∧
        (∀ k < 5, t.getMem (narrAddr (5 + 5 * c + k) + 16#64) =
          BitVec.ofNat 64 ((FracCodec.decode smallRadices smallVal).getD (9 + 5 * c + k) 0)) ∧
        (∀ idx < 5 + 5 * c, t.getMem (narrAddr idx + 16#64) = s.getMem (narrAddr idx + 16#64)) ∧
        RegsPreserved usBodyClob s t ∧
        MemEqOutside [(0x2000, 0x3640)] s t := by
  intro rem
  induction rem with
  | zero =>
    intro j hsum v_cur hv s hpc hx8 hx9 hx18 hx19 hx20 hdig hprev
    have hj : j = 4 := by omega
    subst hj
    have hv64 : v_cur < 2 ^ 64 := lt_trans hv (by decide)
    have hsub : CodeAt image (base + BitVec.ofNat 64 (4 * 79)) usBlkFin := usBlkFin_at hcode
    have hobl : usSymFin.res.obligs s := by
      simp only [Result.obligs, usSymFin.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
        hx8, hx18, show (5#64 : Word).toNat % 64 = 5 from rfl, fin_narr16_addr_eq hc (by decide : 4 < 5)]
      exact narrAddr_valid (by omega) (by decide) (by decide)
    have hst : Steps image _ 13 22 _ := Steps.of_eq (symRun_reloc usSymFin usIndepFin hsub s hpc hobl) rfl rfl
    set t := usSymFin.res.st.toState s (usSymFin.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 79) - 0x1000#64)) with ht
    have htpc : t.pc = base + BitVec.ofNat 64 (4 * 92) := by
      simp only [ht, SymState.toState_pc, usSymFin.res, E.eval, BinOp.eval, CmpOp.eval, hx18]
      rw [bv_ofNat_add, bv_ult_ofNat (by decide) (by decide)]
      simp only [show ¬ (4 + 1 < 5) by decide, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 79)) (BitVec.ofNat 64 (4 * 13))
    have ht8 : t.getReg .x8 = BitVec.ofNat 64 c := by
      simp only [ht, SymState.toState_getReg, usSymFin.res, RegFile.get, E.eval, hx8]
    have ht9 : t.getReg .x9 = BitVec.ofNat 64 1161 := by
      simp only [ht, SymState.toState_getReg, usSymFin.res, RegFile.get, E.eval, hx9]
    have ht20 : t.getReg .x20 = BitVec.ofNat 64 67 := by
      simp only [ht, SymState.toState_getReg, usSymFin.res, RegFile.get, E.eval, hx20]
    have hne : ∀ a b : Word, a.toNat ≠ b.toNat → a ≠ b := fun _ _ h he => h (congrArg BitVec.toNat he)
    have hmem : MemEqOutside [(0x2000, 0x3640)] s t := SymState.memEqOutside s _ (by
      intro kv hkv addr had
      simp only [usSymFin.res, List.mem_singleton] at hkv
      subst hkv; simp only [Addr.eval, E.eval, BinOp.eval, hx8, hx18, show (5#64 : Word).toNat % 64 = 5 from rfl]
      exact memEq_of_sd_fin hc (by decide : 4 < 5) addr had)
    have hnarr : ∀ k < 5, t.getMem (narrAddr (5 + 5 * c + k) + 16#64) =
        BitVec.ofNat 64 ((FracCodec.decode smallRadices smallVal).getD (9 + 5 * c + k) 0) := by
      intro k hk
      simp only [ht, SymState.toState_getMem, usSymFin.res, memEval, Addr.eval, E.eval, BinOp.eval,
        hx8, hx18, hx19, hx20, show (5#64 : Word).toNat % 64 = 5 from rfl, fin_narr16_addr_eq hc (by decide : 4 < 5)]
      by_cases hk4 : k = 4
      · subst hk4
        rw [if_pos rfl, rv64_remu_ofNat' v_cur 67 hv64 (by decide) (by decide)]
        have := hdig 0 (by decide); exact congrArg (BitVec.ofNat 64) (by simpa using this)
      · rw [if_neg (hne _ _ (by rw [narrAddr_off_toNat (by omega) (by decide), narrAddr_off_toNat (by omega) (by decide)]; omega))]
        exact hprev k (by omega)
    have hkeep : ∀ idx < 5 + 5 * c, t.getMem (narrAddr idx + 16#64) = s.getMem (narrAddr idx + 16#64) := by
      intro idx hidx
      simp only [ht, SymState.toState_getMem, usSymFin.res, memEval, Addr.eval, E.eval, BinOp.eval,
        hx8, hx18, show (5#64 : Word).toNat % 64 = 5 from rfl, fin_narr16_addr_eq hc (by decide : 4 < 5)]
      rw [if_neg (hne _ _ (by rw [narrAddr_off_toNat (by omega) (by decide), narrAddr_off_toNat (by omega) (by decide)]; omega))]
    exact ⟨t, hst, htpc, ht8, ht9, ht20, hnarr, hkeep,
      SymState.regsPreserved usPresFin s _, hmem⟩
  | succ rem ih =>
    intro j hsum v_cur hv s hpc hx8 hx9 hx18 hx19 hx20 hdig hprev
    have hj5 : j < 5 := by omega
    have hv64 : v_cur < 2 ^ 64 := lt_trans hv (lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (by omega : rem + 2 ≤ 5)) (by decide))
    have hsub : CodeAt image (base + BitVec.ofNat 64 (4 * 79)) usBlkFin := usBlkFin_at hcode
    have hobl : usSymFin.res.obligs s := by
      simp only [Result.obligs, usSymFin.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
        hx8, hx18, show (5#64 : Word).toNat % 64 = 5 from rfl, fin_narr16_addr_eq hc hj5]
      exact narrAddr_valid (by omega) (by decide) (by decide)
    have hst : Steps image _ 13 22 _ := Steps.of_eq (symRun_reloc usSymFin usIndepFin hsub s hpc hobl) rfl rfl
    set s1 := usSymFin.res.st.toState s (usSymFin.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 79) - 0x1000#64)) with hs1
    have hs1pc : s1.pc = base + BitVec.ofNat 64 (4 * 79) := by
      simp only [hs1, SymState.toState_pc, usSymFin.res, E.eval, BinOp.eval, CmpOp.eval, hx18]
      rw [bv_ofNat_add, bv_ult_ofNat (by omega) (by decide)]
      simp only [show j + 1 < 5 by omega, decide_true, ↓reduceIte]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 79)) 0#64
    have hs1_8 : s1.getReg .x8 = BitVec.ofNat 64 c := by
      simp only [hs1, SymState.toState_getReg, usSymFin.res, RegFile.get, E.eval, hx8]
    have hs1_9 : s1.getReg .x9 = BitVec.ofNat 64 1161 := by
      simp only [hs1, SymState.toState_getReg, usSymFin.res, RegFile.get, E.eval, hx9]
    have hs1_18 : s1.getReg .x18 = BitVec.ofNat 64 (j + 1) := by
      simp only [hs1, SymState.toState_getReg, usSymFin.res, RegFile.get, E.eval, BinOp.eval, hx18, bv_ofNat_add]
    have hs1_19 : s1.getReg .x19 = BitVec.ofNat 64 (v_cur / 67) := by
      simp only [hs1, SymState.toState_getReg, usSymFin.res, RegFile.get, E.eval, BinOp.eval, hx19, hx20]
      exact rv64_divu_ofNat' v_cur 67 hv64 (by decide) (by decide)
    have hs1_20 : s1.getReg .x20 = BitVec.ofNat 64 67 := by
      simp only [hs1, SymState.toState_getReg, usSymFin.res, RegFile.get, E.eval, hx20]
    have hregs1 : RegsPreserved usBodyClob s s1 := SymState.regsPreserved usPresFin s _
    have hne : ∀ a b : Word, a.toNat ≠ b.toNat → a ≠ b := fun _ _ h he => h (congrArg BitVec.toNat he)
    have hmem1 : MemEqOutside [(0x2000, 0x3640)] s s1 := SymState.memEqOutside s _ (by
      intro kv hkv addr had
      simp only [usSymFin.res, List.mem_singleton] at hkv
      subst hkv; simp only [Addr.eval, E.eval, BinOp.eval, hx8, hx18, show (5#64 : Word).toNat % 64 = 5 from rfl]
      exact memEq_of_sd_fin hc hj5 addr had)
    have hnarr1 : ∀ k < j + 1, s1.getMem (narrAddr (5 + 5 * c + k) + 16#64) =
        BitVec.ofNat 64 ((FracCodec.decode smallRadices smallVal).getD (9 + 5 * c + k) 0) := by
      intro k hk
      simp only [hs1, SymState.toState_getMem, usSymFin.res, memEval, Addr.eval, E.eval, BinOp.eval,
        hx8, hx18, hx19, hx20, show (5#64 : Word).toNat % 64 = 5 from rfl, fin_narr16_addr_eq hc hj5]
      by_cases hkj : k = j
      · subst hkj
        rw [if_pos rfl, rv64_remu_ofNat' v_cur 67 hv64 (by decide) (by decide)]
        have := hdig 0 (by omega); exact congrArg (BitVec.ofNat 64) (by simpa using this)
      · rw [if_neg (hne _ _ (by rw [narrAddr_off_toNat (by omega) (by decide), narrAddr_off_toNat (by omega) (by decide)]; omega))]
        exact hprev k (by omega)
    have hkeep1 : ∀ idx < 5 + 5 * c, s1.getMem (narrAddr idx + 16#64) = s.getMem (narrAddr idx + 16#64) := by
      intro idx hidx
      simp only [hs1, SymState.toState_getMem, usSymFin.res, memEval, Addr.eval, E.eval, BinOp.eval,
        hx8, hx18, show (5#64 : Word).toNat % 64 = 5 from rfl, fin_narr16_addr_eq hc hj5]
      rw [if_neg (hne _ _ (by rw [narrAddr_off_toNat (by omega) (by decide), narrAddr_off_toNat (by omega) (by decide)]; omega))]
    have hv' : v_cur / 67 < 67 ^ (rem + 1) := by
      rw [Nat.div_lt_iff_lt_mul (by decide), Nat.mul_comm, ← pow_succ']; exact hv
    have hdig' : ∀ m < rem + 1, ((v_cur / 67) / 67 ^ m) % 67 =
        (FracCodec.decode smallRadices smallVal).getD (9 + 5 * c + (j + 1) + m) 0 := by
      intro m hm
      rw [Nat.div_div_eq_div_mul, Nat.mul_comm 67 (67 ^ m), ← pow_succ]
      simpa [Nat.add_assoc, Nat.add_comm 1 m] using hdig (m + 1) (by omega)
    obtain ⟨t, htail, htpc, ht8, ht9, ht20, hnarr, hkeepTail, hregsTail, hmemTail⟩ :=
      ih (j + 1) (by omega) (v_cur / 67) hv' s1 hs1pc hs1_8 hs1_9 hs1_18 hs1_19 hs1_20 hdig' hnarr1
    exact ⟨t, Steps.of_eq (hst.trans htail) (by omega) (by omega), htpc, ht8, ht9, ht20, hnarr,
      fun idx hidx => (hkeepTail idx hidx).trans (hkeep1 idx hidx),
      hregs1.trans hregsTail (fun _ h => h) (fun _ h => h), hmem1.trans hmemTail⟩

theorem us_fchunk_loop {image : Image} {base : Word}
    (hcode : CodeAt image base unpackSigCode)
    (hdm : CodeAt image (base - 0x80#64) divModLimbsCode)
    (smallVal : Nat) :
    ∀ (rem c : Nat) (_hsum : c + (rem + 1) = 34) (ls : List Nat) (s : MachineState),
      s.pc = base + BitVec.ofNat 64 (4 * 74) →
      s.getReg .x8 = BitVec.ofNat 64 c →
      s.getReg .x9 = BitVec.ofNat 64 1161 →
      s.getReg .x20 = BitVec.ofNat 64 67 →
      ls.length = N_LIMBS → FracCodec.LimbsOK ls → LimbsAt s ls →
      FracCodec.ofLimbs ls = smallVal / (smallRadices.take (9 + 5 * c)).prod →
      (∀ idx < 5 + 5 * c, s.getMem (narrAddr idx + 16#64) =
        BitVec.ofNat 64 ((FracCodec.decode smallRadices smallVal).getD (4 + idx) 0)) →
      ∃ t : MachineState, ∃ ls', Steps image s (376 * (rem + 1)) (643 * (rem + 1)) t ∧
        t.pc = base + BitVec.ofNat 64 (4 * 95) ∧
        t.getReg .x9 = BitVec.ofNat 64 1161 ∧
        ls'.length = N_LIMBS ∧ FracCodec.LimbsOK ls' ∧ LimbsAt t ls' ∧
        FracCodec.ofLimbs ls' = smallVal / (smallRadices.take 179).prod ∧
        (∀ idx < 175, t.getMem (narrAddr idx + 16#64) =
          BitVec.ofNat 64 ((FracCodec.decode smallRadices smallVal).getD (4 + idx) 0)) ∧
        RegsPreserved usBodyClob s t ∧
        MemEqOutside unpackRestRanges s t := by
  intro rem
  induction rem with
  | zero =>
    intro c hsum ls s hpc hx8 hx9 hx20 hlen hok hlimbs hof hprev
    have hc : c = 33 := by omega
    subst hc
    have hsub0 : CodeAt image (base + BitVec.ofNat 64 (4 * 74)) usBlkFC0 := usBlkFC0_at hcode
    have hst0 : Steps image _ 2 2 _ := Steps.of_eq (symRun_reloc usSymFC0 usIndepFC0 hsub0 s hpc trivial) rfl rfl
    set s1 := usSymFC0.res.st.toState s (usSymFC0.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 74) - 0x1000#64)) with hs1
    have hs1pc : s1.pc = base + BitVec.ofNat 64 (4 * 76) := by
      simp only [hs1, SymState.toState_pc, usSymFC0.res, E.eval]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 74)) (BitVec.ofNat 64 (4 * 2))
    have hs1_8 : s1.getReg .x8 = BitVec.ofNat 64 33 := by
      simp only [hs1, SymState.toState_getReg, usSymFC0.res, RegFile.get, E.eval, hx8]
    have hs1_9 : s1.getReg .x9 = BitVec.ofNat 64 1161 := by
      simp only [hs1, SymState.toState_getReg, usSymFC0.res, RegFile.get, E.eval, hx9]
    have hs1_10 : s1.getReg .x10 = BitVec.ofNat 64 (67 ^ 5) := by
      simp only [hs1, SymState.toState_getReg, usSymFC0.res, RegFile.get, E.eval]; rfl
    have hs1_20 : s1.getReg .x20 = BitVec.ofNat 64 67 := by
      simp only [hs1, SymState.toState_getReg, usSymFC0.res, RegFile.get, E.eval, hx20]
    have hregs0 : RegsPreserved usBodyClob s s1 := SymState.regsPreserved usPresFC0 s _
    have hmem01 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil usMemFC0 s _
    have hs1_limbs : LimbsAt s1 ls := fun i hi => by
      have := hlimbs i hi; unfold MachineState.getWord32; simp only [hmem01]; exact this
    obtain ⟨t1, hdm1, ht1pc, ht1_limbs, ht1_10, hregsDm, hmemDm⟩ :=
      us_call_divModLimbs hcode hdm 76 (by decide) 0xe51ff0ef#32 (BitVec.ofNat 21 0x1ffe50)
        rfl decode_jal_76 (by decide) s1 hs1pc (67 ^ 5) (by decide) (by decide) ls hlen hok hs1_limbs hs1_10
    have hqr := FracCodec.divModLimbs32_spec (by decide : 0 < 67 ^ 5) ls
    have hok' := (FracCodec.divModLimbs32_ok (by decide : 0 < 67 ^ 5) (by decide : 67 ^ 5 ≤ 2 ^ 32) hok).1
    have hlen' : (FracCodec.divModLimbs32 (67 ^ 5) ls).1.length = N_LIMBS := by simp [hlen]
    have ht1_8 : t1.getReg .x8 = BitVec.ofNat 64 33 := by rw [hregsDm .x8 (by decide), hs1_8]
    have ht1_9 : t1.getReg .x9 = BitVec.ofNat 64 1161 := by rw [hregsDm .x9 (by decide), hs1_9]
    have ht1_20 : t1.getReg .x20 = BitVec.ofNat 64 67 := by rw [hregsDm .x20 (by decide), hs1_20]
    have hsub1 : CodeAt image (base + BitVec.ofNat 64 (4 * 77)) usBlkFC1 := usBlkFC1_at hcode
    have hst1 : Steps image _ 2 2 _ := Steps.of_eq (symRun_reloc usSymFC1 usIndepFC1 hsub1 t1 ht1pc trivial) rfl rfl
    set s2 := usSymFC1.res.st.toState t1 (usSymFC1.res.pc.eval t1 + (base + BitVec.ofNat 64 (4 * 77) - 0x1000#64)) with hs2
    have hs2pc : s2.pc = base + BitVec.ofNat 64 (4 * 79) := by
      simp only [hs2, SymState.toState_pc, usSymFC1.res, E.eval]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 77)) (BitVec.ofNat 64 (4 * 2))
    have hs2_8 : s2.getReg .x8 = BitVec.ofNat 64 33 := by
      simp only [hs2, SymState.toState_getReg, usSymFC1.res, RegFile.get, E.eval, ht1_8]
    have hs2_9 : s2.getReg .x9 = BitVec.ofNat 64 1161 := by
      simp only [hs2, SymState.toState_getReg, usSymFC1.res, RegFile.get, E.eval, ht1_9]
    have hs2_18 : s2.getReg .x18 = BitVec.ofNat 64 0 := by
      simp only [hs2, SymState.toState_getReg, usSymFC1.res, RegFile.get, E.eval]
    have hs2_19 : s2.getReg .x19 = BitVec.ofNat 64 (FracCodec.divModLimbs32 (67 ^ 5) ls).2 := by
      simp only [hs2, SymState.toState_getReg, usSymFC1.res, RegFile.get, E.eval, ht1_10]
    have hs2_20 : s2.getReg .x20 = BitVec.ofNat 64 67 := by
      simp only [hs2, SymState.toState_getReg, usSymFC1.res, RegFile.get, E.eval, ht1_20]
    have hregs1 : RegsPreserved usBodyClob t1 s2 := SymState.regsPreserved usPresFC1 t1 _
    have hmem12 : ∀ a, s2.getMem a = t1.getMem a := SymState.memEq_of_nil usMemFC1 t1 _
    have hs2_limbs : LimbsAt s2 _ := fun i hi => by
      have := ht1_limbs i hi; unfold MachineState.getWord32; simp only [hmem12]; exact this
    have hv_cur : (FracCodec.divModLimbs32 (67 ^ 5) ls).2 < 67 ^ 5 := by
      rw [hqr.2]; exact Nat.mod_lt _ (by decide)
    have hdig : ∀ m < 5, ((FracCodec.divModLimbs32 (67 ^ 5) ls).2 / 67 ^ m) % 67 =
        (FracCodec.decode smallRadices smallVal).getD (9 + 5 * 33 + 0 + m) 0 := by
      intro m hm
      rw [hqr.2, hof, mod_pow_div_pow_mod _ 67 5 m (by decide) hm,
        Nat.div_div_eq_div_mul, ← smallRadices_take_prod_add (9 + 5 * 33) m (by omega)
          (fun j hj => smallRadices_getElem_hi (by omega) (by omega)),
        getD_decode_smallRadices (by omega), smallRadices_getElem_hi (by omega) (by omega)]
    obtain ⟨s3, hfin, hs3pc, hs3_8, hs3_9, hs3_20, hs3_cur, hs3_keep, hregsFin, hmemFin⟩ :=
      us_fin_loop hcode smallVal 33 (by decide) 4 0 (by decide) _ hv_cur s2 hs2pc hs2_8 hs2_9 hs2_18 hs2_19 hs2_20
        hdig (fun _ h => by omega)
    have hsubN : CodeAt image (base + BitVec.ofNat 64 (4 * 92)) usBlkFCNext := usBlkFCNext_at hcode
    have hstN : Steps image _ 3 3 _ := Steps.of_eq (symRun_reloc usSymFCNext usIndepFCNext hsubN s3 hs3pc trivial) rfl rfl
    set t := usSymFCNext.res.st.toState s3 (usSymFCNext.res.pc.eval s3 + (base + BitVec.ofNat 64 (4 * 92) - 0x1000#64)) with ht
    have htpc : t.pc = base + BitVec.ofNat 64 (4 * 95) := by
      simp only [ht, SymState.toState_pc, usSymFCNext.res, E.eval, BinOp.eval, CmpOp.eval, hs3_8]
      rw [bv_ofNat_add, bv_ult_ofNat (by decide) (by decide)]
      simp only [show ¬ (33 + 1 < 34) by decide, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 92)) (BitVec.ofNat 64 (4 * 3))
    have ht9 : t.getReg .x9 = BitVec.ofNat 64 1161 := by
      simp only [ht, SymState.toState_getReg, usSymFCNext.res, RegFile.get, E.eval, hs3_9]
    have hregsN : RegsPreserved usBodyClob s3 t := SymState.regsPreserved usPresFCNext s3 _
    have hmemN : ∀ a, t.getMem a = s3.getMem a := SymState.memEq_of_nil usMemFCNext s3 _
    have ht_limbs : LimbsAt t _ := fun i hi => by
      have := (limbsAt_of_narr_memEq hmemFin hs2_limbs) i hi
      unfold MachineState.getWord32; simp only [hmemN]; exact this
    have hof' : FracCodec.ofLimbs (FracCodec.divModLimbs32 (67 ^ 5) ls).1 = smallVal / (smallRadices.take 179).prod := by
      rw [hqr.1, hof, Nat.div_div_eq_div_mul,
        show 179 = (9 + 5 * 33) + 5 by decide,
        smallRadices_take_prod_add (9 + 5 * 33) 5 (by decide)
          (fun j hj => smallRadices_getElem_hi (by omega) (by omega))]
    have hnarr : ∀ idx < 175, t.getMem (narrAddr idx + 16#64) =
        BitVec.ofNat 64 ((FracCodec.decode smallRadices smallVal).getD (4 + idx) 0) := by
      intro idx hidx; rw [hmemN]
      by_cases h170 : idx < 170
      · rw [hs3_keep idx h170, hmem12, hmemDm _ (by rw [narrAddr_off_toNat (by omega) (by decide)]; omega), hmem01]
        exact hprev idx h170
      · have heq := hs3_cur (idx - 170) (by omega)
        simpa [show 5 + 5 * 33 + (idx - 170) = idx by omega, show 9 + 5 * 33 + (idx - 170) = 4 + idx by omega] using heq
    have hregsAll : RegsPreserved usBodyClob s t :=
      (((hregs0.trans hregsDm (fun _ h => h) dm_sub_body).trans hregs1 (fun _ h => h) (fun _ h => h)).trans
        hregsFin (fun _ h => h) (fun _ h => h)).trans hregsN (fun _ h => h) (fun _ h => h)
    have hmem01' : MemEqOutside unpackRestRanges s s1 := fun a _ => hmem01 a
    have hmemAll : MemEqOutside unpackRestRanges s t :=
      ((hmem01'.trans (memEq_of_limbs hmemDm)).trans
        (fun a _ => hmem12 a)).trans ((memEq_narr_to_rest hmemFin).trans (fun a _ => hmemN a))
    exact ⟨t, _, Steps.of_eq ((((hst0.trans hdm1).trans hst1).trans hfin).trans hstN) (by omega) (by omega),
      htpc, ht9, hlen', hok', ht_limbs, hof', hnarr, hregsAll, hmemAll⟩
  | succ rem ih =>
    intro c hsum ls s hpc hx8 hx9 hx20 hlen hok hlimbs hof hprev
    have hc34 : c < 34 := by omega
    have hsub0 : CodeAt image (base + BitVec.ofNat 64 (4 * 74)) usBlkFC0 := usBlkFC0_at hcode
    have hst0 : Steps image _ 2 2 _ := Steps.of_eq (symRun_reloc usSymFC0 usIndepFC0 hsub0 s hpc trivial) rfl rfl
    set s1 := usSymFC0.res.st.toState s (usSymFC0.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 74) - 0x1000#64)) with hs1
    have hs1pc : s1.pc = base + BitVec.ofNat 64 (4 * 76) := by
      simp only [hs1, SymState.toState_pc, usSymFC0.res, E.eval]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 74)) (BitVec.ofNat 64 (4 * 2))
    have hs1_8 : s1.getReg .x8 = BitVec.ofNat 64 c := by
      simp only [hs1, SymState.toState_getReg, usSymFC0.res, RegFile.get, E.eval, hx8]
    have hs1_9 : s1.getReg .x9 = BitVec.ofNat 64 1161 := by
      simp only [hs1, SymState.toState_getReg, usSymFC0.res, RegFile.get, E.eval, hx9]
    have hs1_10 : s1.getReg .x10 = BitVec.ofNat 64 (67 ^ 5) := by
      simp only [hs1, SymState.toState_getReg, usSymFC0.res, RegFile.get, E.eval]; rfl
    have hs1_20 : s1.getReg .x20 = BitVec.ofNat 64 67 := by
      simp only [hs1, SymState.toState_getReg, usSymFC0.res, RegFile.get, E.eval, hx20]
    have hregs0 : RegsPreserved usBodyClob s s1 := SymState.regsPreserved usPresFC0 s _
    have hmem01 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil usMemFC0 s _
    have hs1_limbs : LimbsAt s1 ls := fun i hi => by
      have := hlimbs i hi; unfold MachineState.getWord32; simp only [hmem01]; exact this
    obtain ⟨t1, hdm1, ht1pc, ht1_limbs, ht1_10, hregsDm, hmemDm⟩ :=
      us_call_divModLimbs hcode hdm 76 (by decide) 0xe51ff0ef#32 (BitVec.ofNat 21 0x1ffe50)
        rfl decode_jal_76 (by decide) s1 hs1pc (67 ^ 5) (by decide) (by decide) ls hlen hok hs1_limbs hs1_10
    have hqr := FracCodec.divModLimbs32_spec (by decide : 0 < 67 ^ 5) ls
    have hok' := (FracCodec.divModLimbs32_ok (by decide : 0 < 67 ^ 5) (by decide : 67 ^ 5 ≤ 2 ^ 32) hok).1
    have hlen' : (FracCodec.divModLimbs32 (67 ^ 5) ls).1.length = N_LIMBS := by simp [hlen]
    have ht1_8 : t1.getReg .x8 = BitVec.ofNat 64 c := by rw [hregsDm .x8 (by decide), hs1_8]
    have ht1_9 : t1.getReg .x9 = BitVec.ofNat 64 1161 := by rw [hregsDm .x9 (by decide), hs1_9]
    have ht1_20 : t1.getReg .x20 = BitVec.ofNat 64 67 := by rw [hregsDm .x20 (by decide), hs1_20]
    have hsub1 : CodeAt image (base + BitVec.ofNat 64 (4 * 77)) usBlkFC1 := usBlkFC1_at hcode
    have hst1 : Steps image _ 2 2 _ := Steps.of_eq (symRun_reloc usSymFC1 usIndepFC1 hsub1 t1 ht1pc trivial) rfl rfl
    set s2 := usSymFC1.res.st.toState t1 (usSymFC1.res.pc.eval t1 + (base + BitVec.ofNat 64 (4 * 77) - 0x1000#64)) with hs2
    have hs2pc : s2.pc = base + BitVec.ofNat 64 (4 * 79) := by
      simp only [hs2, SymState.toState_pc, usSymFC1.res, E.eval]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 77)) (BitVec.ofNat 64 (4 * 2))
    have hs2_8 : s2.getReg .x8 = BitVec.ofNat 64 c := by
      simp only [hs2, SymState.toState_getReg, usSymFC1.res, RegFile.get, E.eval, ht1_8]
    have hs2_9 : s2.getReg .x9 = BitVec.ofNat 64 1161 := by
      simp only [hs2, SymState.toState_getReg, usSymFC1.res, RegFile.get, E.eval, ht1_9]
    have hs2_18 : s2.getReg .x18 = BitVec.ofNat 64 0 := by
      simp only [hs2, SymState.toState_getReg, usSymFC1.res, RegFile.get, E.eval]
    have hs2_19 : s2.getReg .x19 = BitVec.ofNat 64 (FracCodec.divModLimbs32 (67 ^ 5) ls).2 := by
      simp only [hs2, SymState.toState_getReg, usSymFC1.res, RegFile.get, E.eval, ht1_10]
    have hs2_20 : s2.getReg .x20 = BitVec.ofNat 64 67 := by
      simp only [hs2, SymState.toState_getReg, usSymFC1.res, RegFile.get, E.eval, ht1_20]
    have hregs1 : RegsPreserved usBodyClob t1 s2 := SymState.regsPreserved usPresFC1 t1 _
    have hmem12 : ∀ a, s2.getMem a = t1.getMem a := SymState.memEq_of_nil usMemFC1 t1 _
    have hs2_limbs : LimbsAt s2 _ := fun i hi => by
      have := ht1_limbs i hi; unfold MachineState.getWord32; simp only [hmem12]; exact this
    have hv_cur : (FracCodec.divModLimbs32 (67 ^ 5) ls).2 < 67 ^ 5 := by
      rw [hqr.2]; exact Nat.mod_lt _ (by decide)
    have hdig : ∀ m < 5, ((FracCodec.divModLimbs32 (67 ^ 5) ls).2 / 67 ^ m) % 67 =
        (FracCodec.decode smallRadices smallVal).getD (9 + 5 * c + 0 + m) 0 := by
      intro m hm
      rw [hqr.2, hof, mod_pow_div_pow_mod _ 67 5 m (by decide) hm,
        Nat.div_div_eq_div_mul, ← smallRadices_take_prod_add (9 + 5 * c) m (by omega)
          (fun j hj => smallRadices_getElem_hi (by omega) (by omega)),
        getD_decode_smallRadices (by omega), smallRadices_getElem_hi (by omega) (by omega),
        show 9 + 5 * c + m = 9 + 5 * c + 0 + m by omega]
    obtain ⟨s3, hfin, hs3pc, hs3_8, hs3_9, hs3_20, hs3_cur, hs3_keep, hregsFin, hmemFin⟩ :=
      us_fin_loop hcode smallVal c hc34 4 0 (by decide) _ hv_cur s2 hs2pc hs2_8 hs2_9 hs2_18 hs2_19 hs2_20
        hdig (fun _ h => by omega)
    have hsubN : CodeAt image (base + BitVec.ofNat 64 (4 * 92)) usBlkFCNext := usBlkFCNext_at hcode
    have hstN : Steps image _ 3 3 _ := Steps.of_eq (symRun_reloc usSymFCNext usIndepFCNext hsubN s3 hs3pc trivial) rfl rfl
    set s4 := usSymFCNext.res.st.toState s3 (usSymFCNext.res.pc.eval s3 + (base + BitVec.ofNat 64 (4 * 92) - 0x1000#64)) with hs4
    have hs4pc : s4.pc = base + BitVec.ofNat 64 (4 * 74) := by
      simp only [hs4, SymState.toState_pc, usSymFCNext.res, E.eval, BinOp.eval, CmpOp.eval, hs3_8]
      rw [bv_ofNat_add, bv_ult_ofNat (by omega) (by decide)]
      simp only [show c + 1 < 34 by omega, decide_true, ↓reduceIte]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 92)) 0xffffffffffffffb8#64
    have hs4_8 : s4.getReg .x8 = BitVec.ofNat 64 (c + 1) := by
      simp only [hs4, SymState.toState_getReg, usSymFCNext.res, RegFile.get, E.eval, BinOp.eval, hs3_8, bv_ofNat_add]
    have hs4_9 : s4.getReg .x9 = BitVec.ofNat 64 1161 := by
      simp only [hs4, SymState.toState_getReg, usSymFCNext.res, RegFile.get, E.eval, hs3_9]
    have hs4_20 : s4.getReg .x20 = BitVec.ofNat 64 67 := by
      simp only [hs4, SymState.toState_getReg, usSymFCNext.res, RegFile.get, E.eval, hs3_20]
    have hregsN : RegsPreserved usBodyClob s3 s4 := SymState.regsPreserved usPresFCNext s3 _
    have hmemN : ∀ a, s4.getMem a = s3.getMem a := SymState.memEq_of_nil usMemFCNext s3 _
    have hs4_limbs : LimbsAt s4 _ := fun i hi => by
      have := (limbsAt_of_narr_memEq hmemFin hs2_limbs) i hi
      unfold MachineState.getWord32; simp only [hmemN]; exact this
    have hof' : FracCodec.ofLimbs (FracCodec.divModLimbs32 (67 ^ 5) ls).1 =
        smallVal / (smallRadices.take (9 + 5 * (c + 1))).prod := by
      rw [hqr.1, hof, Nat.div_div_eq_div_mul,
        show 9 + 5 * (c + 1) = (9 + 5 * c) + 5 by omega,
        smallRadices_take_prod_add (9 + 5 * c) 5 (by omega)
          (fun j hj => smallRadices_getElem_hi (by omega) (by omega))]
    have hnarr4 : ∀ idx < 5 + 5 * (c + 1), s4.getMem (narrAddr idx + 16#64) =
        BitVec.ofNat 64 ((FracCodec.decode smallRadices smallVal).getD (4 + idx) 0) := by
      intro idx hidx; rw [hmemN]
      by_cases hprev_idx : idx < 5 + 5 * c
      · rw [hs3_keep idx hprev_idx, hmem12, hmemDm _ (by rw [narrAddr_off_toNat (by omega) (by decide)]; omega), hmem01]
        exact hprev idx hprev_idx
      · have heq := hs3_cur (idx - (5 + 5 * c)) (by omega)
        simpa [show 5 + 5 * c + (idx - (5 + 5 * c)) = idx by omega,
          show 9 + 5 * c + (idx - (5 + 5 * c)) = 4 + idx by omega] using heq
    have hregsHead : RegsPreserved usBodyClob s s4 :=
      (((hregs0.trans hregsDm (fun _ h => h) dm_sub_body).trans hregs1 (fun _ h => h) (fun _ h => h)).trans
        hregsFin (fun _ h => h) (fun _ h => h)).trans hregsN (fun _ h => h) (fun _ h => h)
    have hmem01' : MemEqOutside unpackRestRanges s s1 := fun a _ => hmem01 a
    have hmemHead : MemEqOutside unpackRestRanges s s4 :=
      ((hmem01'.trans (memEq_of_limbs hmemDm)).trans
        (fun a _ => hmem12 a)).trans ((memEq_narr_to_rest hmemFin).trans (fun a _ => hmemN a))
    obtain ⟨t, ls', htail, htpc, ht9, hlen_t, hok_t, ht_limbs, ht_of, ht_narr, hregsTail, hmemTail⟩ :=
      ih (c + 1) (by omega) _ s4 hs4pc hs4_8 hs4_9 hs4_20 hlen' hok' hs4_limbs hof' hnarr4
    exact ⟨t, ls', Steps.of_eq (((((hst0.trans hdm1).trans hst1).trans hfin).trans hstN).trans htail) (by omega) (by omega),
      htpc, ht9, hlen_t, hok_t, ht_limbs, ht_of, ht_narr,
      hregsHead.trans hregsTail (fun _ h => h) (fun _ h => h), hmemHead.trans hmemTail⟩

theorem us_frem_loop {image : Image} {base : Word}
    (hcode : CodeAt image base unpackSigCode)
    (hdm : CodeAt image (base - 0x80#64) divModLimbsCode)
    (smallVal : Nat) :
    ∀ (rem k : Nat) (_hsum : k + (rem + 1) = 2) (ls : List Nat) (s : MachineState),
      s.pc = base + BitVec.ofNat 64 (4 * 97) →
      s.getReg .x8 = BitVec.ofNat 64 (175 + k) →
      s.getReg .x9 = BitVec.ofNat 64 1161 →
      s.getReg .x18 = BitVec.ofNat 64 177 →
      ls.length = N_LIMBS → FracCodec.LimbsOK ls → LimbsAt s ls →
      FracCodec.ofLimbs ls = smallVal / (smallRadices.take (179 + k)).prod →
      (∀ idx < 175 + k, s.getMem (narrAddr idx + 16#64) =
        BitVec.ofNat 64 ((FracCodec.decode smallRadices smallVal).getD (4 + idx) 0)) →
      ∃ t : MachineState, ∃ ls', Steps image s (311 * (rem + 1)) (533 * (rem + 1)) t ∧
        t.pc = base + BitVec.ofNat 64 (4 * 105) ∧
        t.getReg .x9 = BitVec.ofNat 64 1161 ∧
        ls'.length = N_LIMBS ∧ FracCodec.LimbsOK ls' ∧ LimbsAt t ls' ∧
        FracCodec.ofLimbs ls' = smallVal / smallRadices.prod ∧
        (∀ idx < 177, t.getMem (narrAddr idx + 16#64) =
          BitVec.ofNat 64 ((FracCodec.decode smallRadices smallVal).getD (4 + idx) 0)) ∧
        RegsPreserved usBodyClob s t ∧
        MemEqOutside unpackRestRanges s t := by
  intro rem
  induction rem with
  | zero =>
    intro k hsum ls s hpc hx8 hx9 hx18 hlen hok hlimbs hof hprev
    have hk : k = 1 := by omega
    subst hk
    have h5 : (5#64 : Word).toNat % 64 = 5 := rfl
    have hsub0 : CodeAt image (base + BitVec.ofNat 64 (4 * 97)) usBlkFR0 := usBlkFR0_at hcode
    have hst0 : Steps image _ 1 1 _ := Steps.of_eq (symRun_reloc usSymFR0 usIndepFR0 hsub0 s hpc trivial) rfl rfl
    set s1 := usSymFR0.res.st.toState s (usSymFR0.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 97) - 0x1000#64)) with hs1
    have hs1pc : s1.pc = base + BitVec.ofNat 64 (4 * 98) := by
      simp only [hs1, SymState.toState_pc, usSymFR0.res, E.eval]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 97)) (BitVec.ofNat 64 (4 * 1))
    have hs1_8 : s1.getReg .x8 = BitVec.ofNat 64 176 := by
      simp only [hs1, SymState.toState_getReg, usSymFR0.res, RegFile.get, E.eval, hx8]
    have hs1_9 : s1.getReg .x9 = BitVec.ofNat 64 1161 := by
      simp only [hs1, SymState.toState_getReg, usSymFR0.res, RegFile.get, E.eval, hx9]
    have hs1_10 : s1.getReg .x10 = BitVec.ofNat 64 67 := by
      simp only [hs1, SymState.toState_getReg, usSymFR0.res, RegFile.get, E.eval]
    have hs1_18 : s1.getReg .x18 = BitVec.ofNat 64 177 := by
      simp only [hs1, SymState.toState_getReg, usSymFR0.res, RegFile.get, E.eval, hx18]
    have hregs0 : RegsPreserved usBodyClob s s1 := SymState.regsPreserved usPresFR0 s _
    have hmem01 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil usMemFR0 s _
    have hs1_limbs : LimbsAt s1 ls := fun i hi => by
      have := hlimbs i hi; unfold MachineState.getWord32; simp only [hmem01]; exact this
    obtain ⟨t1, hdm, ht1pc, ht1_limbs, ht1_10, hregsDm, hmemDm⟩ :=
      us_call_divModLimbs hcode hdm 98 (by decide) 0xdf9ff0ef#32 (BitVec.ofNat 21 0x1ffdf8)
        rfl decode_jal_98 (by decide) s1 hs1pc 67 (by decide) (by decide) ls hlen hok hs1_limbs hs1_10
    have hqr := FracCodec.divModLimbs32_spec (by decide : 0 < 67) ls
    have hok' := (FracCodec.divModLimbs32_ok (by decide : 0 < 67) (by decide : 67 ≤ 2 ^ 32) hok).1
    have hlen' : (FracCodec.divModLimbs32 67 ls).1.length = N_LIMBS := by simp [hlen]
    have ht1_8 : t1.getReg .x8 = BitVec.ofNat 64 176 := by rw [hregsDm .x8 (by decide), hs1_8]
    have ht1_9 : t1.getReg .x9 = BitVec.ofNat 64 1161 := by rw [hregsDm .x9 (by decide), hs1_9]
    have ht1_18 : t1.getReg .x18 = BitVec.ofNat 64 177 := by rw [hregsDm .x18 (by decide), hs1_18]
    have hsub1 : CodeAt image (base + BitVec.ofNat 64 (4 * 99)) usBlkFR1 := usBlkFR1_at hcode
    have hobl1 : usSymFR1.res.obligs t1 := by
      simp only [Result.obligs, usSymFR1.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
        ht1_8, h5, narr16_addr_eq (by decide : 176 < 177)]
      exact narrAddr_valid (by decide) (by decide) (by decide)
    have hst1 : Steps image _ 6 6 _ := Steps.of_eq (symRun_reloc usSymFR1 usIndepFR1 hsub1 t1 ht1pc hobl1) rfl rfl
    set t := usSymFR1.res.st.toState t1 (usSymFR1.res.pc.eval t1 + (base + BitVec.ofNat 64 (4 * 99) - 0x1000#64)) with ht
    have htpc : t.pc = base + BitVec.ofNat 64 (4 * 105) := by
      simp only [ht, SymState.toState_pc, usSymFR1.res, E.eval, BinOp.eval, CmpOp.eval, ht1_8, ht1_18]
      rw [bv_ofNat_add, bv_ult_ofNat (by decide) (by decide)]
      simp only [show ¬ (176 + 1 < 177) by decide, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 99)) (BitVec.ofNat 64 (4 * 6))
    have ht9 : t.getReg .x9 = BitVec.ofNat 64 1161 := by
      simp only [ht, SymState.toState_getReg, usSymFR1.res, RegFile.get, E.eval, ht1_9]
    have hregs1 : RegsPreserved usBodyClob t1 t := SymState.regsPreserved usPresFR1 t1 _
    have hmem1 : MemEqOutside [(0x2000, 0x3640)] t1 t := SymState.memEqOutside t1 _ (by
      intro kv hkv addr had
      simp only [usSymFR1.res, List.mem_singleton] at hkv
      subst hkv; simp only [Addr.eval, E.eval, BinOp.eval, ht1_8, h5]
      exact memEq_of_sd_narr (by decide : 176 < 177) addr had)
    have hne : ∀ a b : Word, a.toNat ≠ b.toNat → a ≠ b := fun _ _ h he => h (congrArg BitVec.toNat he)
    have ht_limbs : LimbsAt t _ := limbsAt_of_narr_memEq hmem1 ht1_limbs
    have hof' : FracCodec.ofLimbs (FracCodec.divModLimbs32 67 ls).1 = smallVal / smallRadices.prod := by
      have h180 : 179 + 1 = 180 := rfl
      rw [hqr.1, hof, Nat.div_div_eq_div_mul, h180,
        ← smallRadices_getElem_hi (by decide : 9 ≤ 180) (by decide : 180 < 181),
        ← smallRadices_take_prod_succ (i := 180) (by decide),
        List.take_of_length_le (by rw [smallRadices_len])]
    have hnarr : ∀ idx < 177, t.getMem (narrAddr idx + 16#64) =
        BitVec.ofNat 64 ((FracCodec.decode smallRadices smallVal).getD (4 + idx) 0) := by
      intro idx hidx
      simp only [ht, SymState.toState_getMem, usSymFR1.res, memEval, Addr.eval, E.eval, BinOp.eval,
        ht1_8, h5, narr16_addr_eq (by decide : 176 < 177)]
      by_cases h176 : idx = 176
      · subst h176
        rw [if_pos rfl, ht1_10, hqr.2, hof, getD_decode_smallRadices (by decide : 180 < 181),
          smallRadices_getElem_hi (by decide) (by decide)]
      · rw [if_neg (hne _ _ (by rw [narrAddr_off_toNat (by omega) (by decide), narrAddr_off_toNat (by decide) (by decide)]; omega))]
        rw [hmemDm _ (by rw [narrAddr_off_toNat (by omega) (by decide)]; omega), hmem01]
        exact hprev idx (by omega)
    exact ⟨t, _, Steps.of_eq ((hst0.trans hdm).trans hst1) (by omega) (by omega), htpc, ht9,
      hlen', hok', ht_limbs, hof', hnarr,
      (hregs0.trans hregsDm (fun _ h => h) dm_sub_body).trans hregs1 (fun _ h => h) (fun _ h => h),
      (by
        have hmem01' : MemEqOutside unpackRestRanges s s1 := fun a _ => hmem01 a
        exact (hmem01'.trans (memEq_of_limbs hmemDm)).trans (memEq_narr_to_rest hmem1))⟩
  | succ rem ih =>
    intro k hsum ls s hpc hx8 hx9 hx18 hlen hok hlimbs hof hprev
    have hk0 : k = 0 := by omega
    subst hk0
    have h5 : (5#64 : Word).toNat % 64 = 5 := rfl
    have hsub0 : CodeAt image (base + BitVec.ofNat 64 (4 * 97)) usBlkFR0 := usBlkFR0_at hcode
    have hst0 : Steps image _ 1 1 _ := Steps.of_eq (symRun_reloc usSymFR0 usIndepFR0 hsub0 s hpc trivial) rfl rfl
    set s1 := usSymFR0.res.st.toState s (usSymFR0.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 97) - 0x1000#64)) with hs1
    have hs1pc : s1.pc = base + BitVec.ofNat 64 (4 * 98) := by
      simp only [hs1, SymState.toState_pc, usSymFR0.res, E.eval]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 97)) (BitVec.ofNat 64 (4 * 1))
    have hs1_8 : s1.getReg .x8 = BitVec.ofNat 64 175 := by
      simp only [hs1, SymState.toState_getReg, usSymFR0.res, RegFile.get, E.eval, hx8]
    have hs1_9 : s1.getReg .x9 = BitVec.ofNat 64 1161 := by
      simp only [hs1, SymState.toState_getReg, usSymFR0.res, RegFile.get, E.eval, hx9]
    have hs1_10 : s1.getReg .x10 = BitVec.ofNat 64 67 := by
      simp only [hs1, SymState.toState_getReg, usSymFR0.res, RegFile.get, E.eval]
    have hs1_18 : s1.getReg .x18 = BitVec.ofNat 64 177 := by
      simp only [hs1, SymState.toState_getReg, usSymFR0.res, RegFile.get, E.eval, hx18]
    have hregs0 : RegsPreserved usBodyClob s s1 := SymState.regsPreserved usPresFR0 s _
    have hmem01 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil usMemFR0 s _
    have hs1_limbs : LimbsAt s1 ls := fun i hi => by
      have := hlimbs i hi; unfold MachineState.getWord32; simp only [hmem01]; exact this
    obtain ⟨t1, hdm, ht1pc, ht1_limbs, ht1_10, hregsDm, hmemDm⟩ :=
      us_call_divModLimbs hcode hdm 98 (by decide) 0xdf9ff0ef#32 (BitVec.ofNat 21 0x1ffdf8)
        rfl decode_jal_98 (by decide) s1 hs1pc 67 (by decide) (by decide) ls hlen hok hs1_limbs hs1_10
    have hqr := FracCodec.divModLimbs32_spec (by decide : 0 < 67) ls
    have hok' := (FracCodec.divModLimbs32_ok (by decide : 0 < 67) (by decide : 67 ≤ 2 ^ 32) hok).1
    have hlen' : (FracCodec.divModLimbs32 67 ls).1.length = N_LIMBS := by simp [hlen]
    have ht1_8 : t1.getReg .x8 = BitVec.ofNat 64 175 := by rw [hregsDm .x8 (by decide), hs1_8]
    have ht1_9 : t1.getReg .x9 = BitVec.ofNat 64 1161 := by rw [hregsDm .x9 (by decide), hs1_9]
    have ht1_18 : t1.getReg .x18 = BitVec.ofNat 64 177 := by rw [hregsDm .x18 (by decide), hs1_18]
    have hsub1 : CodeAt image (base + BitVec.ofNat 64 (4 * 99)) usBlkFR1 := usBlkFR1_at hcode
    have hobl1 : usSymFR1.res.obligs t1 := by
      simp only [Result.obligs, usSymFR1.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
        ht1_8, h5, narr16_addr_eq (by decide : 175 < 177)]
      exact narrAddr_valid (by decide) (by decide) (by decide)
    have hst1 : Steps image _ 6 6 _ := Steps.of_eq (symRun_reloc usSymFR1 usIndepFR1 hsub1 t1 ht1pc hobl1) rfl rfl
    set s2 := usSymFR1.res.st.toState t1 (usSymFR1.res.pc.eval t1 + (base + BitVec.ofNat 64 (4 * 99) - 0x1000#64)) with hs2
    have hs2pc : s2.pc = base + BitVec.ofNat 64 (4 * 97) := by
      simp only [hs2, SymState.toState_pc, usSymFR1.res, E.eval, BinOp.eval, CmpOp.eval, ht1_8, ht1_18]
      rw [bv_ofNat_add, bv_ult_ofNat (by decide) (by decide)]
      simp only [show 175 + 1 < 177 by decide, decide_true, ↓reduceIte]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 99)) 0xfffffffffffffff8#64
    have hs2_8 : s2.getReg .x8 = BitVec.ofNat 64 (175 + 1) := by
      simp only [hs2, SymState.toState_getReg, usSymFR1.res, RegFile.get, E.eval, BinOp.eval, ht1_8, bv_ofNat_add]
    have hs2_9 : s2.getReg .x9 = BitVec.ofNat 64 1161 := by
      simp only [hs2, SymState.toState_getReg, usSymFR1.res, RegFile.get, E.eval, ht1_9]
    have hs2_18 : s2.getReg .x18 = BitVec.ofNat 64 177 := by
      simp only [hs2, SymState.toState_getReg, usSymFR1.res, RegFile.get, E.eval, ht1_18]
    have hregs1 : RegsPreserved usBodyClob t1 s2 := SymState.regsPreserved usPresFR1 t1 _
    have hmem1 : MemEqOutside [(0x2000, 0x3640)] t1 s2 := SymState.memEqOutside t1 _ (by
      intro kv hkv addr had
      simp only [usSymFR1.res, List.mem_singleton] at hkv
      subst hkv; simp only [Addr.eval, E.eval, BinOp.eval, ht1_8, h5]
      exact memEq_of_sd_narr (by decide : 175 < 177) addr had)
    have hne : ∀ a b : Word, a.toNat ≠ b.toNat → a ≠ b := fun _ _ h he => h (congrArg BitVec.toNat he)
    have hs2_limbs : LimbsAt s2 _ := limbsAt_of_narr_memEq hmem1 ht1_limbs
    have hof' : FracCodec.ofLimbs (FracCodec.divModLimbs32 67 ls).1 = smallVal / (smallRadices.take (179 + 1)).prod := by
      rw [hqr.1, hof, Nat.div_div_eq_div_mul, Nat.add_zero 179,
        ← smallRadices_getElem_hi (by decide : 9 ≤ 179) (by decide : 179 < 181),
        ← smallRadices_take_prod_succ (i := 179) (by decide)]
    have hnarr2 : ∀ idx < 175 + 1, s2.getMem (narrAddr idx + 16#64) =
        BitVec.ofNat 64 ((FracCodec.decode smallRadices smallVal).getD (4 + idx) 0) := by
      intro idx hidx
      simp only [hs2, SymState.toState_getMem, usSymFR1.res, memEval, Addr.eval, E.eval, BinOp.eval,
        ht1_8, h5, narr16_addr_eq (by decide : 175 < 177)]
      by_cases h175 : idx = 175
      · subst h175
        rw [if_pos rfl, ht1_10, hqr.2, hof, getD_decode_smallRadices (by decide : 179 < 181),
          smallRadices_getElem_hi (by decide) (by decide)]
      · rw [if_neg (hne _ _ (by rw [narrAddr_off_toNat (by omega) (by decide), narrAddr_off_toNat (by decide) (by decide)]; omega))]
        rw [hmemDm _ (by rw [narrAddr_off_toNat (by omega) (by decide)]; omega), hmem01]
        exact hprev idx (by omega)
    have hrem_zero : rem = 0 := by omega
    subst hrem_zero
    obtain ⟨t, ls', htail, htpc, ht9, hlen_t, hok_t, ht_limbs, ht_of, ht_narr, hregsTail, hmemTail⟩ :=
      ih 1 (by decide) _ s2 hs2pc hs2_8 hs2_9 hs2_18 hlen' hok' hs2_limbs hof' hnarr2
    have hregsHead : RegsPreserved usBodyClob s s2 :=
      (hregs0.trans hregsDm (fun _ h => h) dm_sub_body).trans hregs1 (fun _ h => h) (fun _ h => h)
    have hmem01' : MemEqOutside unpackRestRanges s s1 := fun a _ => hmem01 a
    have hmemHead : MemEqOutside unpackRestRanges s s2 :=
      (hmem01'.trans (memEq_of_limbs hmemDm)).trans (memEq_narr_to_rest hmem1)
    exact ⟨t, ls', Steps.of_eq (((hst0.trans hdm).trans hst1).trans htail) (by omega) (by omega),
      htpc, ht9, hlen_t, hok_t, ht_limbs, ht_of, ht_narr,
      hregsHead.trans hregsTail (fun _ h => h) (fun _ h => h), hmemHead.trans hmemTail⟩

theorem us_stage4 {image : Image} {base : Word}
    (hcode : CodeAt image base unpackSigCode)
    (hdm : CodeAt image (base - 0x80#64) divModLimbsCode)
    (smallVal : Nat) (ls : List Nat) (s : MachineState)
    (hpc : s.pc = base + BitVec.ofNat 64 (4 * 74))
    (hx8 : s.getReg .x8 = 0#64) (hx9 : s.getReg .x9 = BitVec.ofNat 64 1161) (hx20 : s.getReg .x20 = BitVec.ofNat 64 67)
    (hlen : ls.length = N_LIMBS) (hok : FracCodec.LimbsOK ls) (hlimbs : LimbsAt s ls)
    (hof : FracCodec.ofLimbs ls = smallVal / (smallRadices.take 9).prod)
    (hprev : ∀ idx < 5, s.getMem (narrAddr idx + 16#64) =
      BitVec.ofNat 64 ((FracCodec.decode smallRadices smallVal).getD (4 + idx) 0)) :
    ∃ t : MachineState, ∃ ls', Steps image s 13408 22930 t ∧
      t.pc = base + BitVec.ofNat 64 (4 * 105) ∧
      t.getReg .x9 = BitVec.ofNat 64 1161 ∧
      ls'.length = N_LIMBS ∧ FracCodec.LimbsOK ls' ∧ LimbsAt t ls' ∧
      FracCodec.ofLimbs ls' = smallVal / smallRadices.prod ∧
      (∀ idx < 177, t.getMem (narrAddr idx + 16#64) =
        BitVec.ofNat 64 ((FracCodec.decode smallRadices smallVal).getD (4 + idx) 0)) ∧
      RegsPreserved usBodyClob s t ∧
      MemEqOutside unpackRestRanges s t := by
  obtain ⟨u, ls1, hfc, hupc, hu9, hlen1, hok1, hu_limbs, hu_of, hu_narr, hregsFC, hmemFC⟩ :=
    us_fchunk_loop hcode hdm smallVal 33 0 (by decide) ls s hpc hx8 hx9 hx20 hlen hok hlimbs hof hprev
  have hsubI : CodeAt image (base + BitVec.ofNat 64 (4 * 95)) usBlkFRInit := usBlkFRInit_at hcode
  have hstI : Steps image _ 2 2 _ := Steps.of_eq (symRun_reloc usSymFRInit usIndepFRInit hsubI u hupc trivial) rfl rfl
  set s1 := usSymFRInit.res.st.toState u (usSymFRInit.res.pc.eval u + (base + BitVec.ofNat 64 (4 * 95) - 0x1000#64)) with hs1
  have hs1pc : s1.pc = base + BitVec.ofNat 64 (4 * 97) := by
    simp only [hs1, SymState.toState_pc, usSymFRInit.res, E.eval]
    exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 95)) (BitVec.ofNat 64 (4 * 2))
  have hs1_8 : s1.getReg .x8 = BitVec.ofNat 64 175 := by
    simp only [hs1, SymState.toState_getReg, usSymFRInit.res, RegFile.get, E.eval]
  have hs1_9 : s1.getReg .x9 = BitVec.ofNat 64 1161 := by
    simp only [hs1, SymState.toState_getReg, usSymFRInit.res, RegFile.get, E.eval, hu9]
  have hs1_18 : s1.getReg .x18 = BitVec.ofNat 64 177 := by
    simp only [hs1, SymState.toState_getReg, usSymFRInit.res, RegFile.get, E.eval]
  have hregsI : RegsPreserved usBodyClob u s1 := SymState.regsPreserved usPresFRInit u _
  have hmemI : ∀ a, s1.getMem a = u.getMem a := SymState.memEq_of_nil usMemFRInit u _
  have hs1_limbs : LimbsAt s1 ls1 := fun i hi => by
    have := hu_limbs i hi; unfold MachineState.getWord32; simp only [hmemI]; exact this
  obtain ⟨t, ls', hfr, htpc, ht9, hlen', hok', ht_limbs, ht_of, ht_narr, hregsFR, hmemFR⟩ :=
    us_frem_loop hcode hdm smallVal 1 0 (by decide) ls1 s1 hs1pc hs1_8 hs1_9 hs1_18
      hlen1 hok1 hs1_limbs hu_of (fun idx hidx => by rw [hmemI]; exact hu_narr idx hidx)
  exact ⟨t, ls', Steps.of_eq ((hfc.trans hstI).trans hfr) (by omega) (by omega),
    htpc, ht9, hlen', hok', ht_limbs, ht_of, ht_narr,
    (hregsFC.trans hregsI (fun _ h => h) (fun _ h => h)).trans hregsFR (fun _ h => h) (fun _ h => h),
    (hmemFC.trans (fun a _ => hmemI a)).trans hmemFR⟩


end ShrincsGolfCandidate.Cubic3S.Machine.SigUnpack
