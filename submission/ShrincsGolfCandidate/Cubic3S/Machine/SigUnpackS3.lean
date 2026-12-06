import ShrincsGolfCandidate.Lib.FracCodec
import ShrincsGolfCandidate.Cubic3S.Params
import ShrincsGolfCandidate.Cubic3S.Wire
import ShrincsGolfCandidate.Cubic3S.Machine.Base
import ShrincsGolfCandidate.Cubic3S.Machine.StepMem
import ShrincsGolfCandidate.Cubic3S.Machine.SigMem
import ShrincsGolfCandidate.Cubic3S.Machine.SigUnpackS12

/-!
# `Cubic3S` signature unpacking: stage 3 (`us_s1c` / `us_s1rem`) (`SigUnpackS3.lean`)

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

/-! ### Stage 3 (`us_s1c` + `us_s1rem`): `STEP1_SLOTS = 5` `hi` digits into `NARR[0..4]+16` -/

theorem memEq_of_sd_narr {idx : Nat} (hidx : idx < 177) :
    ∀ wa : Word, (∀ rng ∈ [(0x2000, 0x3640)], wa.toNat < rng.1 ∨ rng.2 ≤ wa.toNat) →
      wa ≠ (BitVec.ofNat 64 idx <<< 5) + 0x2010#64 := by
  intro wa hwa heq
  have h1 := hwa (0x2000, 0x3640) List.mem_cons_self
  have hn : ((BitVec.ofNat 64 idx <<< 5) + 0x2010#64).toNat = 0x2000 + 32 * idx + 16 := by
    rw [BitVec.toNat_add, bv_ofNat_shl, BitVec.toNat_ofNat]
    simp; omega
  rw [heq, hn] at h1; omega

theorem narr16_addr_eq {idx : Nat} (hidx : idx < 177) :
    (BitVec.ofNat 64 idx <<< 5) + 0x2010#64 = narrAddr idx + 16#64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, bv_ofNat_shl, BitVec.toNat_ofNat, narrAddr_off_toNat (by omega) (by decide)]
  simp; omega

theorem fin_narr16_addr_eq {c j : Nat} (hc : c < 34) (hj : j < 5) :
    (((BitVec.ofNat 64 c * 5#64 + BitVec.ofNat 64 j) + 5#64) <<< 5) + 0x2010#64 =
      narrAddr (5 + 5 * c + j) + 16#64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_add, BitVec.toNat_add,
    BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    narrAddr_off_toNat (by omega) (by decide)]
  simp; omega

theorem memEq_of_sd_fin {c j : Nat} (hc : c < 34) (hj : j < 5) :
    ∀ wa : Word, (∀ rng ∈ [(0x2000, 0x3640)], wa.toNat < rng.1 ∨ rng.2 ≤ wa.toNat) →
      wa ≠ (((BitVec.ofNat 64 c * 5#64 + BitVec.ofNat 64 j) + 5#64) <<< 5) + 0x2010#64 := by
  intro wa hwa heq
  have h1 := hwa (0x2000, 0x3640) List.mem_cons_self
  have heq' : wa = narrAddr (5 + 5 * c + j) + 16#64 := heq.trans (fin_narr16_addr_eq hc hj)
  rw [heq', narrAddr_off_toNat (by omega) (by decide)] at h1; omega

theorem us_s1c_loop {image : Image} {base : Word}
    (hcode : CodeAt image base unpackSigCode)
    (smallVal : Nat) :
    ∀ (rem j : Nat) (_hsum : j + (rem + 1) = 4) (v_cur : Nat) (_hv : v_cur < 141 ^ (rem + 1)) (s : MachineState),
      s.pc = base + BitVec.ofNat 64 (4 * 51) →
      s.getReg .x8 = BitVec.ofNat 64 j →
      s.getReg .x9 = BitVec.ofNat 64 1161 →
      s.getReg .x18 = BitVec.ofNat 64 4 →
      s.getReg .x19 = BitVec.ofNat 64 v_cur →
      s.getReg .x20 = BitVec.ofNat 64 141 →
      (∀ m < rem + 1, (v_cur / 141 ^ m) % 141 = (FracCodec.decode smallRadices smallVal).getD (4 + j + m) 0) →
      (∀ k < j, s.getMem (narrAddr k + 16#64) =
        BitVec.ofNat 64 ((FracCodec.decode smallRadices smallVal).getD (4 + k) 0)) →
      ∃ t : MachineState, Steps image s (8 * (rem + 1)) (14 * (rem + 1)) t ∧
        t.pc = base + BitVec.ofNat 64 (4 * 59) ∧
        t.getReg .x9 = BitVec.ofNat 64 1161 ∧
        t.getReg .x20 = BitVec.ofNat 64 141 ∧
        (∀ k < 4, t.getMem (narrAddr k + 16#64) =
          BitVec.ofNat 64 ((FracCodec.decode smallRadices smallVal).getD (4 + k) 0)) ∧
        RegsPreserved usBodyClob s t ∧
        MemEqOutside [(0x2000, 0x3640)] s t := by
  intro rem
  induction rem with
  | zero =>
    intro j hsum v_cur hv s hpc hx8 hx9 hx18 hx19 hx20 hdig hprev
    have hj : j = 3 := by omega
    subst hj
    have hv64 : v_cur < 2 ^ 64 := lt_trans hv (by decide)
    have h5 : (5#64 : Word).toNat % 64 = 5 := rfl
    have hsub : CodeAt image (base + BitVec.ofNat 64 (4 * 51)) usBlkS1CLoop := usBlkS1CLoop_at hcode
    have hobl : usSymS1CLoop.res.obligs s := by
      simp only [Result.obligs, usSymS1CLoop.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
        hx8, h5, narr16_addr_eq (by decide : 3 < 177)]
      exact narrAddr_valid (by decide) (by decide) (by decide)
    have hst : Steps image _ 8 14 _ := Steps.of_eq (symRun_reloc usSymS1CLoop usIndepS1CLoop hsub s hpc hobl) rfl rfl
    set t := usSymS1CLoop.res.st.toState s (usSymS1CLoop.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 51) - 0x1000#64)) with ht
    have htpc : t.pc = base + BitVec.ofNat 64 (4 * 59) := by
      simp only [ht, SymState.toState_pc, usSymS1CLoop.res, E.eval, BinOp.eval, CmpOp.eval, hx8, hx18]
      rw [bv_ofNat_add, bv_ult_ofNat (by decide) (by decide)]
      simp only [show ¬ (3 + 1 < 4) by decide, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 51)) (BitVec.ofNat 64 (4 * 8))
    have ht9 : t.getReg .x9 = BitVec.ofNat 64 1161 := by
      simp only [ht, SymState.toState_getReg, usSymS1CLoop.res, RegFile.get, E.eval, hx9]
    have ht20 : t.getReg .x20 = BitVec.ofNat 64 141 := by
      simp only [ht, SymState.toState_getReg, usSymS1CLoop.res, RegFile.get, E.eval, hx20]
    have hne : ∀ a b : Word, a.toNat ≠ b.toNat → a ≠ b := fun _ _ h he => h (congrArg BitVec.toNat he)
    have hmem : MemEqOutside [(0x2000, 0x3640)] s t := SymState.memEqOutside s _ (by
      intro kv hkv addr had
      simp only [usSymS1CLoop.res, List.mem_singleton] at hkv
      subst hkv; simp only [Addr.eval, E.eval, BinOp.eval, hx8, h5]
      exact memEq_of_sd_narr (by decide : 3 < 177) addr had)
    have hnarr : ∀ k < 4, t.getMem (narrAddr k + 16#64) =
        BitVec.ofNat 64 ((FracCodec.decode smallRadices smallVal).getD (4 + k) 0) := by
      intro k hk
      simp only [ht, SymState.toState_getMem, usSymS1CLoop.res, memEval, Addr.eval, E.eval, BinOp.eval,
        hx8, hx19, hx20, h5, narr16_addr_eq (by decide : 3 < 177)]
      by_cases hk3 : k = 3
      · subst hk3
        rw [if_pos rfl, rv64_remu_ofNat' v_cur 141 hv64 (by decide) (by decide)]
        have := hdig 0 (by decide); exact congrArg (BitVec.ofNat 64) (by simpa using this)
      · rw [if_neg (hne _ _ (by rw [narrAddr_off_toNat (by omega) (by decide), narrAddr_off_toNat (by decide) (by decide)]; omega))]
        exact hprev k (by omega)
    exact ⟨t, hst, htpc, ht9, ht20, hnarr,
      SymState.regsPreserved usPresS1CLoop s _, hmem⟩
  | succ rem ih =>
    intro j hsum v_cur hv s hpc hx8 hx9 hx18 hx19 hx20 hdig hprev
    have hj4 : j < 4 := by omega
    have hv64 : v_cur < 2 ^ 64 := lt_trans hv (lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (by omega : rem + 2 ≤ 4)) (by decide))
    have h5 : (5#64 : Word).toNat % 64 = 5 := rfl
    have hsub : CodeAt image (base + BitVec.ofNat 64 (4 * 51)) usBlkS1CLoop := usBlkS1CLoop_at hcode
    have hobl : usSymS1CLoop.res.obligs s := by
      simp only [Result.obligs, usSymS1CLoop.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
        hx8, h5, narr16_addr_eq (by omega : j < 177)]
      exact narrAddr_valid (by omega) (by decide) (by decide)
    have hst : Steps image _ 8 14 _ := Steps.of_eq (symRun_reloc usSymS1CLoop usIndepS1CLoop hsub s hpc hobl) rfl rfl
    set s1 := usSymS1CLoop.res.st.toState s (usSymS1CLoop.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 51) - 0x1000#64)) with hs1
    have hs1pc : s1.pc = base + BitVec.ofNat 64 (4 * 51) := by
      simp only [hs1, SymState.toState_pc, usSymS1CLoop.res, E.eval, BinOp.eval, CmpOp.eval, hx8, hx18]
      rw [bv_ofNat_add, bv_ult_ofNat (by omega) (by decide)]
      simp only [show j + 1 < 4 by omega, decide_true, ↓reduceIte]
      exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 51)) 0#64
    have hs1_8 : s1.getReg .x8 = BitVec.ofNat 64 (j + 1) := by
      simp only [hs1, SymState.toState_getReg, usSymS1CLoop.res, RegFile.get, E.eval, BinOp.eval, hx8, bv_ofNat_add]
    have hs1_9 : s1.getReg .x9 = BitVec.ofNat 64 1161 := by
      simp only [hs1, SymState.toState_getReg, usSymS1CLoop.res, RegFile.get, E.eval, hx9]
    have hs1_18 : s1.getReg .x18 = BitVec.ofNat 64 4 := by
      simp only [hs1, SymState.toState_getReg, usSymS1CLoop.res, RegFile.get, E.eval, hx18]
    have hs1_19 : s1.getReg .x19 = BitVec.ofNat 64 (v_cur / 141) := by
      simp only [hs1, SymState.toState_getReg, usSymS1CLoop.res, RegFile.get, E.eval, BinOp.eval, hx19, hx20]
      exact rv64_divu_ofNat' v_cur 141 hv64 (by decide) (by decide)
    have hs1_20 : s1.getReg .x20 = BitVec.ofNat 64 141 := by
      simp only [hs1, SymState.toState_getReg, usSymS1CLoop.res, RegFile.get, E.eval, hx20]
    have hregs1 : RegsPreserved usBodyClob s s1 := SymState.regsPreserved usPresS1CLoop s _
    have hne : ∀ a b : Word, a.toNat ≠ b.toNat → a ≠ b := fun _ _ h he => h (congrArg BitVec.toNat he)
    have hmem1 : MemEqOutside [(0x2000, 0x3640)] s s1 := SymState.memEqOutside s _ (by
      intro kv hkv addr had
      simp only [usSymS1CLoop.res, List.mem_singleton] at hkv
      subst hkv; simp only [Addr.eval, E.eval, BinOp.eval, hx8, h5]
      exact memEq_of_sd_narr (by omega : j < 177) addr had)
    have hnarr1 : ∀ k < j + 1, s1.getMem (narrAddr k + 16#64) =
        BitVec.ofNat 64 ((FracCodec.decode smallRadices smallVal).getD (4 + k) 0) := by
      intro k hk
      simp only [hs1, SymState.toState_getMem, usSymS1CLoop.res, memEval, Addr.eval, E.eval, BinOp.eval,
        hx8, hx19, hx20, h5, narr16_addr_eq (by omega : j < 177)]
      by_cases hkj : k = j
      · subst hkj
        rw [if_pos rfl, rv64_remu_ofNat' v_cur 141 hv64 (by decide) (by decide)]
        have := hdig 0 (by omega); exact congrArg (BitVec.ofNat 64) (by simpa using this)
      · rw [if_neg (hne _ _ (by rw [narrAddr_off_toNat (by omega) (by decide), narrAddr_off_toNat (by omega) (by decide)]; omega))]
        exact hprev k (by omega)
    have hv' : v_cur / 141 < 141 ^ (rem + 1) := by
      rw [Nat.div_lt_iff_lt_mul (by decide), Nat.mul_comm, ← pow_succ']; exact hv
    have hdig' : ∀ m < rem + 1, ((v_cur / 141) / 141 ^ m) % 141 =
        (FracCodec.decode smallRadices smallVal).getD (4 + (j + 1) + m) 0 := by
      intro m hm
      rw [Nat.div_div_eq_div_mul, Nat.mul_comm 141 (141 ^ m), ← pow_succ]
      simpa [Nat.add_assoc, show j + 1 + m = j + (m + 1) by omega] using hdig (m + 1) (by omega)
    obtain ⟨t, htail, htpc, ht9, ht20, hnarr, hregsTail, hmemTail⟩ :=
      ih (j + 1) (by omega) (v_cur / 141) hv' s1 hs1pc hs1_8 hs1_9 hs1_18 hs1_19 hs1_20 hdig' hnarr1
    exact ⟨t, Steps.of_eq (hst.trans htail) (by omega) (by omega), htpc, ht9, ht20, hnarr,
      hregs1.trans hregsTail (fun _ h => h) (fun _ h => h), hmem1.trans hmemTail⟩

theorem us_stage3 {image : Image} {base : Word}
    (hcode : CodeAt image base unpackSigCode)
    (hdm : CodeAt image (base - 0x80#64) divModLimbsCode)
    (smallVal : Nat) (ls : List Nat) (s : MachineState)
    (hpc : s.pc = base + BitVec.ofNat 64 (4 * 44))
    (hx9 : s.getReg .x9 = BitVec.ofNat 64 1161)
    (hlen : ls.length = N_LIMBS) (hok : FracCodec.LimbsOK ls) (hlimbs : LimbsAt s ls)
    (hof : FracCodec.ofLimbs ls = smallVal / (smallRadices.take 4).prod) :
    ∃ t : MachineState, ∃ ls', Steps image s 660 1134 t ∧
      t.pc = base + BitVec.ofNat 64 (4 * 74) ∧
      t.getReg .x8 = 0#64 ∧
      t.getReg .x9 = BitVec.ofNat 64 1161 ∧
      t.getReg .x20 = BitVec.ofNat 64 67 ∧
      ls'.length = N_LIMBS ∧ FracCodec.LimbsOK ls' ∧ LimbsAt t ls' ∧
      FracCodec.ofLimbs ls' = smallVal / (smallRadices.take 9).prod ∧
      (∀ k < 5, t.getMem (narrAddr k + 16#64) =
        BitVec.ofNat 64 ((FracCodec.decode smallRadices smallVal).getD (4 + k) 0)) ∧
      RegsPreserved usBodyClob s t ∧
      MemEqOutside unpackRestRanges s t := by
  have h5 : (5#64 : Word).toNat % 64 = 5 := rfl
  -- Part A: s1c (141^4)
  have hsubC0 : CodeAt image (base + BitVec.ofNat 64 (4 * 44)) usBlkS1C0 := usBlkS1C0_at hcode
  have hstC0 : Steps image _ 2 2 _ := Steps.of_eq (symRun_reloc usSymS1C0 usIndepS1C0 hsubC0 s hpc trivial) rfl rfl
  set s1 := usSymS1C0.res.st.toState s (usSymS1C0.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 44) - 0x1000#64)) with hs1
  have hs1pc : s1.pc = base + BitVec.ofNat 64 (4 * 46) := by
    simp only [hs1, SymState.toState_pc, usSymS1C0.res, E.eval]
    exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 44)) (BitVec.ofNat 64 (4 * 2))
  have hs1_9 : s1.getReg .x9 = BitVec.ofNat 64 1161 := by
    simp only [hs1, SymState.toState_getReg, usSymS1C0.res, RegFile.get, E.eval, hx9]
  have hs1_10 : s1.getReg .x10 = BitVec.ofNat 64 (141 ^ 4) := by
    simp only [hs1, SymState.toState_getReg, usSymS1C0.res, RegFile.get, E.eval]; rfl
  have hregsC0 : RegsPreserved usBodyClob s s1 := SymState.regsPreserved usPresS1C0 s _
  have hmemC0 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil usMemS1C0 s _
  have hs1_limbs : LimbsAt s1 ls := fun i hi => by
    have := hlimbs i hi; unfold MachineState.getWord32; simp only [hmemC0]; exact this
  obtain ⟨t1, hdm1, ht1pc, ht1_limbs, ht1_10, hregsDm1, hmemDm1⟩ :=
    us_call_divModLimbs hcode hdm 46 (by decide) 0xec9ff0ef#32 (BitVec.ofNat 21 0x1ffec8)
      rfl decode_jal_46 (by decide) s1 hs1pc (141 ^ 4) (by decide) (by decide) ls hlen hok hs1_limbs hs1_10
  have hqr1 := FracCodec.divModLimbs32_spec (by decide : 0 < 141 ^ 4) ls
  have hok1 := (FracCodec.divModLimbs32_ok (by decide : 0 < 141 ^ 4) (by decide : 141 ^ 4 ≤ 2 ^ 32) hok).1
  have hlen1 : (FracCodec.divModLimbs32 (141 ^ 4) ls).1.length = N_LIMBS := by simp [hlen]
  have ht1_9 : t1.getReg .x9 = BitVec.ofNat 64 1161 := by rw [hregsDm1 .x9 (by decide), hs1_9]
  have hsubC1 : CodeAt image (base + BitVec.ofNat 64 (4 * 47)) usBlkS1C1 := usBlkS1C1_at hcode
  have hstC1 : Steps image _ 4 4 _ := Steps.of_eq (symRun_reloc usSymS1C1 usIndepS1C1 hsubC1 t1 ht1pc trivial) rfl rfl
  set s2 := usSymS1C1.res.st.toState t1 (usSymS1C1.res.pc.eval t1 + (base + BitVec.ofNat 64 (4 * 47) - 0x1000#64)) with hs2
  have hs2pc : s2.pc = base + BitVec.ofNat 64 (4 * 51) := by
    simp only [hs2, SymState.toState_pc, usSymS1C1.res, E.eval]
    exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 47)) (BitVec.ofNat 64 (4 * 4))
  have hs2_8 : s2.getReg .x8 = BitVec.ofNat 64 0 := by
    simp only [hs2, SymState.toState_getReg, usSymS1C1.res, RegFile.get, E.eval]
  have hs2_9 : s2.getReg .x9 = BitVec.ofNat 64 1161 := by
    simp only [hs2, SymState.toState_getReg, usSymS1C1.res, RegFile.get, E.eval, ht1_9]
  have hs2_18 : s2.getReg .x18 = BitVec.ofNat 64 4 := by
    simp only [hs2, SymState.toState_getReg, usSymS1C1.res, RegFile.get, E.eval]
  have hs2_19 : s2.getReg .x19 = BitVec.ofNat 64 (FracCodec.divModLimbs32 (141 ^ 4) ls).2 := by
    simp only [hs2, SymState.toState_getReg, usSymS1C1.res, RegFile.get, E.eval, ht1_10]
  have hs2_20 : s2.getReg .x20 = BitVec.ofNat 64 141 := by
    simp only [hs2, SymState.toState_getReg, usSymS1C1.res, RegFile.get, E.eval]
  have hregsC1 : RegsPreserved usBodyClob t1 s2 := SymState.regsPreserved usPresS1C1 t1 _
  have hmemC1 : ∀ a, s2.getMem a = t1.getMem a := SymState.memEq_of_nil usMemS1C1 t1 _
  have hs2_limbs : LimbsAt s2 (FracCodec.divModLimbs32 (141 ^ 4) ls).1 := fun i hi => by
    have := ht1_limbs i hi; unfold MachineState.getWord32; simp only [hmemC1]; exact this
  have hv_cur1 : (FracCodec.divModLimbs32 (141 ^ 4) ls).2 < 141 ^ 4 := by
    rw [hqr1.2]; exact Nat.mod_lt _ (by decide)
  have hdig1 : ∀ m < 4, ((FracCodec.divModLimbs32 (141 ^ 4) ls).2 / 141 ^ m) % 141 =
      (FracCodec.decode smallRadices smallVal).getD (4 + 0 + m) 0 := by
    intro m hm
    rw [hqr1.2, hof, mod_pow_div_pow_mod _ 141 4 m (by decide) hm,
      Nat.div_div_eq_div_mul, ← smallRadices_take_prod_add 4 m (by omega)
        (fun j hj => smallRadices_getElem_s1 (by omega) (by omega)),
      getD_decode_smallRadices (by omega), smallRadices_getElem_s1 (by omega) (by omega)]
  obtain ⟨s3, hloopC, hs3pc, hs3_9, hs3_20, hs3_narr, hregsLoopC, hmemLoopC⟩ :=
    us_s1c_loop hcode smallVal 3 0 (by decide) _ hv_cur1 s2 hs2pc hs2_8 hs2_9 hs2_18 hs2_19 hs2_20 hdig1 (fun _ h => by omega)
  have hs3_limbs : LimbsAt s3 (FracCodec.divModLimbs32 (141 ^ 4) ls).1 :=
    limbsAt_of_narr_memEq hmemLoopC hs2_limbs
  -- Part B: s1rem (141)
  have hsubR0 : CodeAt image (base + BitVec.ofNat 64 (4 * 59)) usBlkS1R0 := usBlkS1R0_at hcode
  have hstR0 : Steps image _ 1 1 _ := Steps.of_eq (symRun_reloc usSymS1R0 usIndepS1R0 hsubR0 s3 hs3pc trivial) rfl rfl
  set s4 := usSymS1R0.res.st.toState s3 (usSymS1R0.res.pc.eval s3 + (base + BitVec.ofNat 64 (4 * 59) - 0x1000#64)) with hs4
  have hs4pc : s4.pc = base + BitVec.ofNat 64 (4 * 60) := by
    simp only [hs4, SymState.toState_pc, usSymS1R0.res, E.eval]
    exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 59)) (BitVec.ofNat 64 (4 * 1))
  have hs4_9 : s4.getReg .x9 = BitVec.ofNat 64 1161 := by
    simp only [hs4, SymState.toState_getReg, usSymS1R0.res, RegFile.get, E.eval, hs3_9]
  have hs4_10 : s4.getReg .x10 = BitVec.ofNat 64 141 := by
    simp only [hs4, SymState.toState_getReg, usSymS1R0.res, RegFile.get, E.eval]
  have hs4_20 : s4.getReg .x20 = BitVec.ofNat 64 141 := by
    simp only [hs4, SymState.toState_getReg, usSymS1R0.res, RegFile.get, E.eval, hs3_20]
  have hregsR0 : RegsPreserved usBodyClob s3 s4 := SymState.regsPreserved usPresS1R0 s3 _
  have hmemR0 : ∀ a, s4.getMem a = s3.getMem a := SymState.memEq_of_nil usMemS1R0 s3 _
  have hs4_limbs : LimbsAt s4 (FracCodec.divModLimbs32 (141 ^ 4) ls).1 := fun i hi => by
    have := hs3_limbs i hi; unfold MachineState.getWord32; simp only [hmemR0]; exact this
  obtain ⟨t2, hdm2, ht2pc, ht2_limbs, ht2_10, hregsDm2, hmemDm2⟩ :=
    us_call_divModLimbs hcode hdm 60 (by decide) 0xe91ff0ef#32 (BitVec.ofNat 21 0x1ffe90)
      rfl decode_jal_60 (by decide) s4 hs4pc 141 (by decide) (by decide) _ hlen1 hok1 hs4_limbs hs4_10
  have hqr2 := FracCodec.divModLimbs32_spec (by decide : 0 < 141) (FracCodec.divModLimbs32 (141 ^ 4) ls).1
  have hok2 := (FracCodec.divModLimbs32_ok (by decide : 0 < 141) (by decide : 141 ≤ 2 ^ 32) hok1).1
  have hlen2 : (FracCodec.divModLimbs32 141 (FracCodec.divModLimbs32 (141 ^ 4) ls).1).1.length = N_LIMBS := by simp [hlen]
  have ht2_9 : t2.getReg .x9 = BitVec.ofNat 64 1161 := by rw [hregsDm2 .x9 (by decide), hs4_9]
  have ht2_20 : t2.getReg .x20 = BitVec.ofNat 64 141 := by rw [hregsDm2 .x20 (by decide), hs4_20]
  have hsubR1 : CodeAt image (base + BitVec.ofNat 64 (4 * 61)) usBlkS1R1 := usBlkS1R1_at hcode
  have hstR1 : Steps image _ 3 3 _ := Steps.of_eq (symRun_reloc usSymS1R1 usIndepS1R1 hsubR1 t2 ht2pc trivial) rfl rfl
  set s5 := usSymS1R1.res.st.toState t2 (usSymS1R1.res.pc.eval t2 + (base + BitVec.ofNat 64 (4 * 61) - 0x1000#64)) with hs5
  have hs5pc : s5.pc = base + BitVec.ofNat 64 (4 * 64) := by
    simp only [hs5, SymState.toState_pc, usSymS1R1.res, E.eval]
    exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 61)) (BitVec.ofNat 64 (4 * 3))
  have hs5_8 : s5.getReg .x8 = BitVec.ofNat 64 4 := by
    simp only [hs5, SymState.toState_getReg, usSymS1R1.res, RegFile.get, E.eval]
  have hs5_9 : s5.getReg .x9 = BitVec.ofNat 64 1161 := by
    simp only [hs5, SymState.toState_getReg, usSymS1R1.res, RegFile.get, E.eval, ht2_9]
  have hs5_18 : s5.getReg .x18 = BitVec.ofNat 64 5 := by
    simp only [hs5, SymState.toState_getReg, usSymS1R1.res, RegFile.get, E.eval]
  have hs5_19 : s5.getReg .x19 = BitVec.ofNat 64 (FracCodec.divModLimbs32 141 (FracCodec.divModLimbs32 (141 ^ 4) ls).1).2 := by
    simp only [hs5, SymState.toState_getReg, usSymS1R1.res, RegFile.get, E.eval, ht2_10]
  have hs5_20 : s5.getReg .x20 = BitVec.ofNat 64 141 := by
    simp only [hs5, SymState.toState_getReg, usSymS1R1.res, RegFile.get, E.eval, ht2_20]
  have hregsR1 : RegsPreserved usBodyClob t2 s5 := SymState.regsPreserved usPresS1R1 t2 _
  have hmemR1 : ∀ a, s5.getMem a = t2.getMem a := SymState.memEq_of_nil usMemS1R1 t2 _
  have hsubRLoop : CodeAt image (base + BitVec.ofNat 64 (4 * 64)) usBlkS1RLoop := usBlkS1RLoop_at hcode
  have hoblRLoop : usSymS1RLoop.res.obligs s5 := by
    simp only [Result.obligs, usSymS1RLoop.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
      hs5_8, h5, narr16_addr_eq (by decide : 4 < 177)]
    exact narrAddr_valid (by decide) (by decide) (by decide)
  have hstRLoop : Steps image _ 8 14 _ := Steps.of_eq (symRun_reloc usSymS1RLoop usIndepS1RLoop hsubRLoop s5 hs5pc hoblRLoop) rfl rfl
  set s6 := usSymS1RLoop.res.st.toState s5 (usSymS1RLoop.res.pc.eval s5 + (base + BitVec.ofNat 64 (4 * 64) - 0x1000#64)) with hs6
  have hs6pc : s6.pc = base + BitVec.ofNat 64 (4 * 72) := by
    simp only [hs6, SymState.toState_pc, usSymS1RLoop.res, E.eval, BinOp.eval, CmpOp.eval, hs5_8, hs5_18]
    rw [bv_ofNat_add, bv_ult_ofNat (by decide) (by decide)]
    simp only [show ¬ (4 + 1 < 5) by decide, decide_false, Bool.false_eq_true, ↓reduceIte]
    exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 64)) (BitVec.ofNat 64 (4 * 8))
  have hs6_9 : s6.getReg .x9 = BitVec.ofNat 64 1161 := by
    simp only [hs6, SymState.toState_getReg, usSymS1RLoop.res, RegFile.get, E.eval, hs5_9]
  have hregsRLoop : RegsPreserved usBodyClob s5 s6 := SymState.regsPreserved usPresS1RLoop s5 _
  have hmemRLoop : MemEqOutside [(0x2000, 0x3640)] s5 s6 := SymState.memEqOutside s5 _ (by
    intro kv hkv addr had
    simp only [usSymS1RLoop.res, List.mem_singleton] at hkv
    subst hkv; simp only [Addr.eval, E.eval, BinOp.eval, hs5_8, h5]
    exact memEq_of_sd_narr (by decide : 4 < 177) addr had)
  have hsubEnd : CodeAt image (base + BitVec.ofNat 64 (4 * 72)) usBlkS1End := usBlkS1End_at hcode
  have hstEnd : Steps image _ 2 2 _ := Steps.of_eq (symRun_reloc usSymS1End usIndepS1End hsubEnd s6 hs6pc trivial) rfl rfl
  set t := usSymS1End.res.st.toState s6 (usSymS1End.res.pc.eval s6 + (base + BitVec.ofNat 64 (4 * 72) - 0x1000#64)) with ht
  have htpc : t.pc = base + BitVec.ofNat 64 (4 * 74) := by
    simp only [ht, SymState.toState_pc, usSymS1End.res, E.eval]
    exact bv_reloc_pc base (BitVec.ofNat 64 (4 * 72)) (BitVec.ofNat 64 (4 * 2))
  have ht8 : t.getReg .x8 = 0#64 := by simp only [ht, SymState.toState_getReg, usSymS1End.res, RegFile.get, E.eval]
  have ht9 : t.getReg .x9 = BitVec.ofNat 64 1161 := by
    simp only [ht, SymState.toState_getReg, usSymS1End.res, RegFile.get, E.eval, hs6_9]
  have ht20 : t.getReg .x20 = BitVec.ofNat 64 67 := by
    simp only [ht, SymState.toState_getReg, usSymS1End.res, RegFile.get, E.eval]
  have hregsEnd : RegsPreserved usBodyClob s6 t := SymState.regsPreserved usPresS1End s6 _
  have hmemEnd : ∀ a, t.getMem a = s6.getMem a := SymState.memEq_of_nil usMemS1End s6 _
  have hsteps := ((((((((hstC0.trans hdm1).trans hstC1).trans hloopC).trans hstR0).trans hdm2).trans hstR1).trans hstRLoop).trans hstEnd)
  have ht_limbs : LimbsAt t (FracCodec.divModLimbs32 141 (FracCodec.divModLimbs32 (141 ^ 4) ls).1).1 := by
    have hs5_limbs : LimbsAt s5 _ := fun i hi => by
      have := ht2_limbs i hi; unfold MachineState.getWord32; simp only [hmemR1]; exact this
    have hs6_limbs : LimbsAt s6 _ := limbsAt_of_narr_memEq hmemRLoop hs5_limbs
    exact fun i hi => by have := hs6_limbs i hi; unfold MachineState.getWord32; simp only [hmemEnd]; exact this
  have hof1 : FracCodec.ofLimbs (FracCodec.divModLimbs32 (141 ^ 4) ls).1 = smallVal / (smallRadices.take 8).prod := by
    rw [hqr1.1, hof, Nat.div_div_eq_div_mul, ← smallRadices_take_prod_add 4 4 (by omega)
      (fun j hj => smallRadices_getElem_s1 (by omega) (by omega))]
  have hof2 : FracCodec.ofLimbs (FracCodec.divModLimbs32 141 (FracCodec.divModLimbs32 (141 ^ 4) ls).1).1 =
      smallVal / (smallRadices.take 9).prod := by
    rw [hqr2.1, hof1, Nat.div_div_eq_div_mul, ← smallRadices_getElem_s1 (i := 8) (by decide) (by decide),
      ← smallRadices_take_prod_succ (i := 8) (by decide)]
  have hv_rem2 : (FracCodec.divModLimbs32 141 (FracCodec.divModLimbs32 (141 ^ 4) ls).1).2 < 141 := by
    rw [hqr2.2]; exact Nat.mod_lt _ (by decide)
  have hv_rem2_64 : (FracCodec.divModLimbs32 141 (FracCodec.divModLimbs32 (141 ^ 4) ls).1).2 < 2 ^ 64 :=
    lt_trans hv_rem2 (by decide)
  have hne : ∀ a b : Word, a.toNat ≠ b.toNat → a ≠ b := fun _ _ h he => h (congrArg BitVec.toNat he)
  have hnarr : ∀ k < 5, t.getMem (narrAddr k + 16#64) =
      BitVec.ofNat 64 ((FracCodec.decode smallRadices smallVal).getD (4 + k) 0) := by
    intro k hk
    rw [hmemEnd]
    simp only [hs6, SymState.toState_getMem, usSymS1RLoop.res, memEval, Addr.eval, E.eval, BinOp.eval,
      hs5_8, hs5_19, hs5_20, h5, narr16_addr_eq (by decide : 4 < 177)]
    by_cases hk4 : k = 4
    · subst hk4
      rw [if_pos rfl, rv64_remu_ofNat' _ 141 hv_rem2_64 (by decide) (by decide),
        Nat.mod_eq_of_lt hv_rem2, hqr2.2, hof1, getD_decode_smallRadices (by decide : 8 < 181),
        smallRadices_getElem_s1 (by decide) (by decide)]
    · rw [if_neg (hne _ _ (by rw [narrAddr_off_toNat (by omega) (by decide), narrAddr_off_toNat (by decide) (by decide)]; omega))]
      rw [hmemR1, hmemDm2 _ (by rw [narrAddr_off_toNat (by omega) (by decide)]; omega), hmemR0]
      exact hs3_narr k (by omega)
  have hregsAll : RegsPreserved usBodyClob s t :=
    (((((((hregsC0.trans hregsDm1 (fun _ h => h) dm_sub_body).trans hregsC1 (fun _ h => h) (fun _ h => h)).trans
      hregsLoopC (fun _ h => h) (fun _ h => h)).trans hregsR0 (fun _ h => h) (fun _ h => h)).trans
      hregsDm2 (fun _ h => h) dm_sub_body).trans hregsR1 (fun _ h => h) (fun _ h => h)).trans
      hregsRLoop (fun _ h => h) (fun _ h => h)).trans hregsEnd (fun _ h => h) (fun _ h => h)
  have hmemC0' : MemEqOutside unpackRestRanges s s1 := fun a _ => hmemC0 a
  have hmemR1' : MemEqOutside unpackRestRanges t2 s5 := fun a _ => hmemR1 a
  have hmemAll : MemEqOutside unpackRestRanges s t :=
    (((((hmemC0'.trans (memEq_of_limbs hmemDm1)).trans
      (fun a _ => hmemC1 a)).trans (memEq_narr_to_rest hmemLoopC)).trans
      (fun a _ => hmemR0 a)).trans (memEq_of_limbs hmemDm2)).trans
      ((hmemR1'.trans (memEq_narr_to_rest hmemRLoop)).trans (fun a _ => hmemEnd a))
  exact ⟨t, _, Steps.of_eq hsteps (by omega) (by omega), htpc, ht8, ht9, ht20, hlen2, hok2, ht_limbs, hof2,
    hnarr, hregsAll, hmemAll⟩


end ShrincsGolfCandidate.Cubic3S.Machine.SigUnpack
