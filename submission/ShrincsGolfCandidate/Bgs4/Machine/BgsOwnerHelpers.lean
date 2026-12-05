import ShrincsGolfCandidate.Bgs4.Scheme
import ShrincsGolfCandidate.Bgs4.Machine.Base
import ShrincsGolfCandidate.Bgs4.Machine.BgsOwnerEdge
import ShrincsGolfCandidate.Bgs4.Machine.BgsOwnerBase

/-!
# BGS owner-tree leaves

The leaf combines its step-1 guard chain with the child-root node when present. The leaf hash is executed
on every layer, and its result is reduced before entering the owner-tree climb.
-/

namespace ShrincsGolfCandidate.Bgs4.Machine.BgsOwnerHelpers

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Wire
open ShrincsGolfCandidate.Bgs4.Codebook
open ShrincsGolfCandidate.Bgs4.Scheme
open ShrincsGolfCandidate.Bgs4.Machine.Rv
open ShrincsGolfCandidate.Bgs4.Machine.Images
open ShrincsGolfCandidate.Bgs4.Machine.Base
open ShrincsGolfCandidate.Bgs4.Machine.BgsOwnerEdge
open ShrincsGolfCandidate.Bgs4.Machine.BgsOwnerBase

set_option maxRecDepth 4000

/-- Registers clobbered by `bboLeafOne_spec` (preserves `sp, gp, tp, s0..s7, s10, s11`). -/
def bboLeafClob : List Reg :=
  [.x1, .x5, .x6, .x7, .x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17, .x24, .x25, .x28, .x29, .x30, .x31]

/-! ============================================================================
    `bboLeafOne_spec` (`idx 50..104` ↔ `Scheme.bgsLeafOneM`)
    ============================================================================ -/

private def leafSaveE (leaf : Nat) (targetLeaf : Option Nat) (cw : Option BgsDigits) : Option Nat :=
  match targetLeaf, cw with
  | some tl, some d => if tl = leaf then some (d ⟨5, by decide⟩).val else none
  | _, _ => none

/-- Phase 2a: `idx 50..69` prepares arguments for `bgs_edge_guard` (`depth = 6, cap = 5`)
    and jumps to `SG_PC_bgs_edge_guard` with `ra = SG_PC_bgs_build_owner + 4*70`. -/
private theorem bboLeafPreGuard_spec
    (pos layer owner leaf : Nat)
    (targetLeaf : Option Nat) (cw : Option BgsDigits) (sd : Node)
    (hl : layer < 16) (hlf : leaf < 32) (hsd_hi : nodeHi sd = false)
    (s : MachineState)
    (hpc : s.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 50))
    (hs0 : s.getReg .x8 = BitVec.ofNat 64 layer)
    (hs1 : s.getReg .x9 = BitVec.ofNat 64 (bgsWord1 pos 0 owner))
    (hs6 : s.getReg .x22 = BitVec.ofNat 64 leaf)
    (ha4 : s.getReg .x14 = nodeLo0 sd)
    (ha5 : s.getReg .x15 = nodeLo1 sd)
    (hccap : CCapAt s)
    (htgt : match (generalizing := false) targetLeaf with
      | none => s.getReg .x19 = 0xffffffffffffffff#64
      | some tl =>
          tl < 32 ∧ s.getReg .x19 = BitVec.ofNat 64 tl ∧
          (∃ d, cw = some d ∧ (∀ j : Fin 6, (d j).val ≤ bgsCap j.val) ∧ BgsDigitsAt s d)) :
    ∃ k t,
      k ≤ 20 ∧
      Steps signImage s k k t ∧
      t.pc = AutoLayout.SG_PC_bgs_edge_guard ∧
      t.getReg .x1 = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 70) ∧
      t.getReg .x10 = packHdr0 TAG_CIRCUIT KIND_BGS_GUARD layer leaf BGS_L 0 0 ∧
      t.getReg .x11 = BitVec.ofNat 64 (bgsWord1 pos 0 owner) ∧
      t.getReg .x12 = BitVec.ofNat 64 (bgsCap BGS_L) ∧
      t.getReg .x14 = nodeLo0 sd ∧
      t.getReg .x15 = nodeLo1 sd ∧
      t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit sd) ∧
      (match (generalizing := false) leafSaveE leaf targetLeaf cw with
        | none => t.getReg .x13 = 0xffffffffffffffff#64
        | some v =>
            v ≤ bgsCap BGS_L ∧
            t.getReg .x13 = BitVec.ofNat 64 v ∧
            t.getReg .x17 = BitVec.ofNat 64 layer) ∧
      RegsPreserved [.x1, .x5, .x7, .x10, .x11, .x12, .x13, .x16, .x17] s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  -- 1. bboBlkLgPre (50..62, 12 steps)
  have hst0 := symRun_reloc bboSymLgPre bboIndepLgPre (bboSub 50 12 (by omega)) s hpc trivial
  set s1 := bboSymLgPre.res.st.toState s
    (bboSymLgPre.res.pc.eval s + (SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 50) - 0x1000#64))
  have hpc1 : s1.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 62) := by
    simp only [s1, SymState.toState_pc, bboSymLgPre.res, E.eval]; decide
  have hr0 : RegsPreserved [.x5, .x7, .x10, .x11, .x16] s s1 := SymState.regsPreserved bboPresLgPre s _
  have hm0 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil bboMemNilLgPre s _
  have hs1_5 : s1.getReg .x5 = ADDR_CCAP := by
    simp only [s1, SymState.toState_getReg, bboSymLgPre.res, RegFile.get, E.eval]; decide
  have hs1_10 : s1.getReg .x10 = packHdr0 TAG_CIRCUIT KIND_BGS_GUARD layer leaf BGS_L 0 0 := by
    simp only [s1, SymState.toState_getReg, bboSymLgPre.res, RegFile.get, E.eval, BinOp.eval, hs0, hs6]
    change (((768#64 ||| (BitVec.ofNat 64 layer <<< 12)) ||| (BitVec.ofNat 64 leaf <<< 16)) |||
      (5#64 <<< 28)) = _
    exact packHdr0_bgsGuard layer leaf BGS_L hl (by omega) (by decide)
  have hs1_11 : s1.getReg .x11 = BitVec.ofNat 64 (bgsWord1 pos 0 owner) := by
    simp only [s1, SymState.toState_getReg, bboSymLgPre.res, RegFile.get, E.eval, hs1]
  have hs1_16 : s1.getReg .x16 = BitVec.ofNat 64 (nodeHiBit sd) := by
    simp only [s1, SymState.toState_getReg, bboSymLgPre.res, RegFile.get, E.eval, nodeHiBit, hsd_hi]; rfl
  -- 2. lbu a2, 6(t0) at idx 62 (1 step)
  have hv1 : accessValid (s1.getReg .x5 + signExtend12 5#12) 1 = true := by
    rw [hs1_5]; decide
  have hst1 := bboLbuAt 62 0x0052c603#32 .x12 .x5 5#12 rfl rfl s1 hpc1 hv1
  set s2 := (s1.setReg .x12 ((s1.getByte (s1.getReg .x5 + signExtend12 5#12)).zeroExtend 64)).setPC
    (SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 63))
  have hr1 : RegsPreserved [.x12] s1 s2 :=
    (setReg_regsPreserved (by decide) s1 _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
  have hm1 : ∀ a, s2.getMem a = s1.getMem a := fun a => by
    rw [MachineState.getMem_setPC, MachineState.getMem_setReg]
  have hs2_12 : s2.getReg .x12 = BitVec.ofNat 64 (bgsCap BGS_L) := by
    rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hs1_5]
    have hbyte : s1.getByte (ADDR_CCAP + signExtend12 5#12) = BitVec.ofNat 8 (bgsCap BGS_L) := by
      have hm_b : s1.getByte (ADDR_CCAP + signExtend12 5#12) = s.getByte (ADDR_CCAP + signExtend12 5#12) := by
        unfold MachineState.getByte; rw [hm0]
      rw [hm_b, show signExtend12 5#12 = BitVec.ofNat 64 5 by decide]
      exact hccap 5 (by decide)
    rw [hbyte]; exact bv_zeroExtend8_ofNat (by decide)
  -- 3. bboBlkLgChk (63..65, 2 steps)
  have hst2 := symRun_reloc bboSymLgChk bboIndepLgChk (bboSub 63 2 (by omega)) s2 rfl trivial
  set s3 := bboSymLgChk.res.st.toState s2
    (bboSymLgChk.res.pc.eval s2 + (SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 63) - 0x1000#64))
  have hr2 : RegsPreserved [.x13] s2 s3 := SymState.regsPreserved bboPresLgChk s2 _
  have hm2 : ∀ a, s3.getMem a = s2.getMem a := SymState.memEq_of_nil bboMemNilLgChk s2 _
  have hr_s_s3 : RegsPreserved [.x5, .x7, .x10, .x11, .x12, .x13, .x16] s s3 :=
    (hr0.trans (c := [.x5, .x7, .x10, .x11, .x12, .x16]) hr1 (by decide) (by decide)).trans hr2 (by decide) (by decide)
  have hm_s_s3 : ∀ a, s3.getMem a = s.getMem a := fun a => (hm2 a).trans ((hm1 a).trans (hm0 a))
  have hs3_13 : s3.getReg .x13 = 0xffffffffffffffff#64 := by
    simp only [s3, SymState.toState_getReg, bboSymLgChk.res, RegFile.get, E.eval]
  have hs2_22 : s2.getReg .x22 = BitVec.ofNat 64 leaf := by
    rw [hr1 .x22 (by decide), hr0 .x22 (by decide), hs6]
  have hs2_19 : s2.getReg .x19 = s.getReg .x19 := by
    rw [hr1 .x19 (by decide), hr0 .x19 (by decide)]
  -- Branch on whether targetLeaf = some leaf
  cases targetLeaf with
  | none =>
    simp only [leafSaveE]
    have hne : BitVec.ofNat 64 leaf ≠ 0xffffffffffffffff#64 := bv_ofNat_ne_neg1 (by omega)
    have hpc3 : s3.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 69) := by
      simp only [s3, SymState.toState_pc, bboSymLgChk.res, E.eval, CmpOp.eval, hs2_22, hs2_19, htgt,
        bne_iff_ne, ne_eq, hne, not_false_eq_true, ↓reduceIte]; decide
    have hst3 := bboCallBegLeaf s3 hpc3
    set t := (s3.setReg .x1 (SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 70))).setPC AutoLayout.SG_PC_bgs_edge_guard
    have hr3 : RegsPreserved [.x1] s3 t :=
      (setReg_regsPreserved (by decide) s3 _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
    refine ⟨16, t, by omega, Steps.of_eq (((hst0.trans hst1).trans hst2).trans hst3) rfl rfl,
      rfl, by rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)],
      by rw [hr3 .x10 (by decide), hr2 .x10 (by decide), hr1 .x10 (by decide), hs1_10],
      by rw [hr3 .x11 (by decide), hr2 .x11 (by decide), hr1 .x11 (by decide), hs1_11],
      by rw [hr3 .x12 (by decide), hr2 .x12 (by decide), hs2_12],
      by rw [hr3 .x14 (by decide), hr_s_s3 .x14 (by decide), ha4],
      by rw [hr3 .x15 (by decide), hr_s_s3 .x15 (by decide), ha5],
      by rw [hr3 .x16 (by decide), hr2 .x16 (by decide), hr1 .x16 (by decide), hs1_16],
      by rw [hr3 .x13 (by decide), hs3_13],
      hr_s_s3.trans hr3 (by decide) (by decide),
      fun a => by rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hm_s_s3 a]⟩
  | some tl =>
    rcases htgt with ⟨htl_lt, hs3_reg, d, rfl, hd_cap, hdig⟩
    simp only [leafSaveE]
    by_cases heq : tl = leaf
    · subst heq
      simp only [↓reduceIte]
      have hpc3 : s3.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 65) := by
        simp only [s3, SymState.toState_pc, bboSymLgChk.res, E.eval, CmpOp.eval, hs2_22, hs2_19, hs3_reg,
          bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]; decide
      -- 4a. bboBlkLgSvPre (65..67, 2 steps)
      have hst3 := symRun_reloc bboSymLgSvPre bboIndepLgSvPre (bboSub 65 2 (by omega)) s3 hpc3 trivial
      set s4 := bboSymLgSvPre.res.st.toState s3
        (bboSymLgSvPre.res.pc.eval s3 + (SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 65) - 0x1000#64))
      have hpc4 : s4.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 67) := by
        simp only [s4, SymState.toState_pc, bboSymLgSvPre.res, E.eval]; decide
      have hr3 : RegsPreserved [.x5] s3 s4 := SymState.regsPreserved bboPresLgSvPre s3 _
      have hm3 : ∀ a, s4.getMem a = s3.getMem a := SymState.memEq_of_nil bboMemNilLgSvPre s3 _
      have hs4_5 : s4.getReg .x5 = ADDR_DIGITS := by
        simp only [s4, SymState.toState_getReg, bboSymLgSvPre.res, RegFile.get, E.eval]; decide
      -- 4b. lbu a3, 6(t0) at idx 67 (1 step)
      have hv4 : accessValid (s4.getReg .x5 + signExtend12 5#12) 1 = true := by
        rw [hs4_5]; decide
      have hst4 := bboLbuAt 67 0x0052c683#32 .x13 .x5 5#12 rfl rfl s4 hpc4 hv4
      set s5 := (s4.setReg .x13 ((s4.getByte (s4.getReg .x5 + signExtend12 5#12)).zeroExtend 64)).setPC
        (SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 68))
      have hr4 : RegsPreserved [.x13] s4 s5 :=
        (setReg_regsPreserved (by decide) s4 _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
      have hm4 : ∀ a, s5.getMem a = s4.getMem a := fun a => by
        rw [MachineState.getMem_setPC, MachineState.getMem_setReg]
      have hs5_13 : s5.getReg .x13 = BitVec.ofNat 64 (d ⟨5, by decide⟩).val := by
        rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide), hs4_5]
        have hbyte : s4.getByte (ADDR_DIGITS + signExtend12 5#12) =
            BitVec.ofNat 8 (d ⟨5, by decide⟩).val := by
          have hm_b : s4.getByte (ADDR_DIGITS + signExtend12 5#12) =
              s.getByte (ADDR_DIGITS + signExtend12 5#12) := by
            unfold MachineState.getByte; rw [hm3, hm_s_s3]
          rw [hm_b, show signExtend12 5#12 = BitVec.ofNat 64 5 by decide]
          exact hdig 5 (by decide)
        rw [hbyte]
        have hd_le : (d ⟨5, by decide⟩).val ≤ bgsCap 5 := hd_cap ⟨5, by decide⟩
        exact bv_zeroExtend8_ofNat (by have := bgsCap_le_9 5; omega)
      -- 4c. bboBlkLgSvPost (68..69, 1 step)
      have hst5 := symRun_reloc bboSymLgSvPost bboIndepLgSvPost (bboSub 68 1 (by omega)) s5 rfl trivial
      set s6 := bboSymLgSvPost.res.st.toState s5
        (bboSymLgSvPost.res.pc.eval s5 + (SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 68) - 0x1000#64))
      have hpc6 : s6.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 69) := by
        simp only [s6, SymState.toState_pc, bboSymLgSvPost.res, E.eval]; decide
      have hr5 : RegsPreserved [.x17] s5 s6 := SymState.regsPreserved bboPresLgSvPost s5 _
      have hm5 : ∀ a, s6.getMem a = s5.getMem a := SymState.memEq_of_nil bboMemNilLgSvPost s5 _
      have hs5_8 : s5.getReg .x8 = BitVec.ofNat 64 layer := by
        rw [hr4 .x8 (by decide), hr3 .x8 (by decide), hr_s_s3 .x8 (by decide), hs0]
      have hs6_17 : s6.getReg .x17 = BitVec.ofNat 64 layer := by
        simp only [s6, SymState.toState_getReg, bboSymLgSvPost.res, RegFile.get, E.eval, BinOp.eval, hs5_8,
          BitVec.add_zero]
      -- 4d. call bgs_edge_guard at idx 69 (1 step)
      have hst6 := bboCallBegLeaf s6 hpc6
      set t := (s6.setReg .x1 (SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 70))).setPC AutoLayout.SG_PC_bgs_edge_guard
      have hr6 : RegsPreserved [.x1] s6 t :=
        (setReg_regsPreserved (by decide) s6 _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
      have hr36 : RegsPreserved [.x1, .x5, .x13, .x17] s3 t :=
        ((hr3.trans (c := [.x5, .x13]) hr4 (by decide) (by decide)).trans (c := [.x5, .x13, .x17]) hr5 (by decide) (by decide)).trans hr6 (by decide) (by decide)
      refine ⟨20, t, by omega,
        Steps.of_eq ((((((hst0.trans hst1).trans hst2).trans hst3).trans hst4).trans hst5).trans hst6) rfl rfl,
        rfl, by rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)],
        by rw [hr36 .x10 (by decide), hr2 .x10 (by decide), hr1 .x10 (by decide), hs1_10],
        by rw [hr36 .x11 (by decide), hr2 .x11 (by decide), hr1 .x11 (by decide), hs1_11],
        by rw [hr36 .x12 (by decide), hr2 .x12 (by decide), hs2_12],
        by rw [hr36 .x14 (by decide), hr_s_s3 .x14 (by decide), ha4],
        by rw [hr36 .x15 (by decide), hr_s_s3 .x15 (by decide), ha5],
        by rw [hr36 .x16 (by decide), hr2 .x16 (by decide), hr1 .x16 (by decide), hs1_16],
        ⟨hd_cap ⟨5, by decide⟩,
         by rw [hr6 .x13 (by decide), hr5 .x13 (by decide), hs5_13],
         by rw [hr6 .x17 (by decide), hs6_17]⟩,
        hr_s_s3.trans hr36 (by decide) (by decide),
        fun a => by rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hm5 a, hm4 a, hm3 a, hm_s_s3 a]⟩
    · simp only [heq, ↓reduceIte]
      have hne : BitVec.ofNat 64 leaf ≠ BitVec.ofNat 64 tl := by
        intro h; exact heq ((bv_ofNat_eq_iff_small (by omega) (by omega)).mp h).symm
      have hpc3 : s3.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 69) := by
        simp only [s3, SymState.toState_pc, bboSymLgChk.res, E.eval, CmpOp.eval, hs2_22, hs2_19, hs3_reg,
          bne_iff_ne, ne_eq, hne, not_false_eq_true, ↓reduceIte]; decide
      have hst3 := bboCallBegLeaf s3 hpc3
      set t := (s3.setReg .x1 (SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 70))).setPC AutoLayout.SG_PC_bgs_edge_guard
      have hr3 : RegsPreserved [.x1] s3 t :=
        (setReg_regsPreserved (by decide) s3 _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
      refine ⟨16, t, by omega, Steps.of_eq (((hst0.trans hst1).trans hst2).trans hst3) rfl rfl,
        rfl, by rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)],
        by rw [hr3 .x10 (by decide), hr2 .x10 (by decide), hr1 .x10 (by decide), hs1_10],
        by rw [hr3 .x11 (by decide), hr2 .x11 (by decide), hr1 .x11 (by decide), hs1_11],
        by rw [hr3 .x12 (by decide), hr2 .x12 (by decide), hs2_12],
        by rw [hr3 .x14 (by decide), hr_s_s3 .x14 (by decide), ha4],
        by rw [hr3 .x15 (by decide), hr_s_s3 .x15 (by decide), ha5],
        by rw [hr3 .x16 (by decide), hr2 .x16 (by decide), hr1 .x16 (by decide), hs1_16],
        by rw [hr3 .x13 (by decide), hs3_13],
        hr_s_s3.trans hr3 (by decide) (by decide),
        fun a => by rw [MachineState.getMem_setPC, MachineState.getMem_setReg, hm_s_s3 a]⟩

private def leafZeroCode := (bboCodeLit.drop 95).take 2
shrincs_block leafZeroRun := symRun {} leafZeroCode 0x1000#64 4

private theorem nextOwnerWord (owner leaf : Nat) (hlf : leaf < 32) :
    (((BitVec.ofNat 64 owner &&& 3#64) <<< 5) ||| BitVec.ofNat 64 leaf) =
      BitVec.ofNat 64 ((owner % 4) * 32 + leaf) := by
  have mask : BitVec.ofNat 64 owner &&& 3#64 = BitVec.ofNat 64 (owner % 4) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, BitVec.toNat_ofNat, show (3#64 : Word).toNat = 2 ^ 2 - 1 by rfl,
      Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 2 ^ 64),
      bv_ofNat_toNat_of_lt (by omega : owner % 4 < 2 ^ 64)]
  rw [mask, BitVec.or_comm, bv_or_shift_eq_add (k := 5) (by omega) (by decide) (by omega), Nat.add_comm]
  rfl

set_option maxHeartbeats 1000000 in
/-- Assemble the leaf hash input, including a zero second payload on the last layer. -/
private theorem bboLeafPack_spec (pos layer owner leaf : Nat) (gEnd : Node)
    (rNext : Option (List (BitVec 256))) (ptr : Word) (hl : layer < 16) (hlf : leaf < 32)
    (s : MachineState) (hpc : s.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 70))
    (hgp : s.getReg .x3 = BitVec.ofNat 64 owner)
    (hs0 : s.getReg .x8 = BitVec.ofNat 64 layer)
    (hs1 : s.getReg .x9 = BitVec.ofNat 64 (bgsWord1 pos 0 owner))
    (hs6 : s.getReg .x22 = BitVec.ofNat 64 leaf)
    (ha4 : s.getReg .x14 = nodeLo0 gEnd) (ha5 : s.getReg .x15 = nodeLo1 gEnd)
    (ha6 : s.getReg .x16 = BitVec.ofNat 64 (nodeHiBit gEnd))
    (hrn : match rNext with
      | none => s.getReg .x18 = 0#64
      | some rs => rs.length = 128 ∧ s.getReg .x18 = ptr ∧ ptr ≠ 0#64 ∧
          ptr.toNat % 8 = 0 ∧ 0x6000 ≤ ptr.toNat ∧ ptr.toNat + 4096 ≤ 0x8000 ∧ RootArrayAt s ptr rs) :
    ∃ k t, k ≤ 33 ∧ Steps signImage s k k t ∧
      t.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 105) ∧
      t.getReg .x5 = 0#64 ∧ t.getReg .x12 = ADDR_HOUT ∧ hashArgumentsValid t = true ∧
      hashInput t = wireBgsLeaf pos 0 layer owner leaf gEnd
        (rNext.map fun rs => merkleNodeOf (rs.getD ((owner % 4) * 32 + leaf) 0)) ∧
      RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x28, .x29, .x30] s t ∧
      MemEqOutside [(0x1000, 0x1040)] s t := by
  let base := SG_PC_bgs_build_owner
  let hdr := (((1024#64 ||| (BitVec.ofNat 64 layer <<< 12)) |||
          (BitVec.ofNat 64 leaf <<< 16)) ||| (BitVec.ofNat 64 (nodeHiBit gEnd) <<< 40))
  have st1 := symRun_reloc bboSymLfPre bboIndepLfPre (bboSub 70 13 (by omega)) s hpc
    (by simp only [Result.obligs, bboSymLfPre.res, Oblig.all])
  let s1 := bboSymLfPre.res.st.toState s (bboSymLfPre.res.pc.eval s + (base + BitVec.ofNat 64 (4 * 70) - 0x1000#64))
  have p1 : s1.pc = base + BitVec.ofNat 64 (4 * 83) := by
    simp only [s1, SymState.toState_pc, bboSymLfPre.res, E.eval]; decide
  have rg1 : RegsPreserved [.x5, .x6, .x7] s s1 := SymState.regsPreserved bboPresLfPre s _
  have mem1 : MemEqOutside [(0x1000, 0x1040)] s s1 := by
    apply SymState.memEqOutside s _
    intro kv hkv a ha
    have out := ha (0x1000, 0x1040) (by simp)
    simp only [bboSymLfPre.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl | rfl <;>
      (simp only [Addr.eval, E.eval]; intro heq; rw [heq] at out; simp at out)
  have hdr1 : s1.getReg .x5 = hdr := by
    simp only [s1, SymState.toState_getReg, bboSymLfPre.res, RegFile.get, E.eval, BinOp.eval, hs0, hs6, ha6]
    rfl
  have buf1 : s1.getReg .x6 = ADDR_HBUF := rfl
  have words1 : s1.getMem 0x1008#64 = BitVec.ofNat 64 (bgsWord1 pos 0 owner) ∧
      s1.getMem 0x1010#64 = nodeLo0 gEnd ∧ s1.getMem 0x1018#64 = nodeLo1 gEnd ∧
      s1.getMem 0x1030#64 = 0#64 ∧ s1.getMem 0x1038#64 = 0#64 := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [s1, SymState.toState_getMem, bboSymLfPre.res, memEval, Addr.eval, E.eval, hs1, ha4, ha5]
  have st2 := symRun_reloc bboSymLfChk bboIndepLfChk (bboSub 83 1 (by omega)) s1 p1 trivial
  let s2 := bboSymLfChk.res.st.toState s1
    (bboSymLfChk.res.pc.eval s1 + (base + BitVec.ofNat 64 (4 * 83) - 0x1000#64))
  have rg2 : RegsPreserved [] s1 s2 := SymState.regsPreserved bboPresLfChk s1 _
  have mem2 : ∀ a, s2.getMem a = s1.getMem a := SymState.memEq_of_nil bboMemNilLfChk s1 _
  let next := rNext.map fun rs => merkleNodeOf (rs.getD ((owner % 4) * 32 + leaf) 0)
  let nodes := match next with | none => [gEnd] | some nd => [gEnd, nd]
  have path : ∃ k u, k ≤ 11 ∧ Steps signImage s2 k k u ∧
      u.pc = base + BitVec.ofNat 64 (4 * 97) ∧
      u.getReg .x5 = packHdr0 TAG_CIRCUIT KIND_BGS_LEAF layer leaf 0 0 (hiMaskOf nodes) ∧
      u.getReg .x28 = nodesPayloadWord nodes 2 ∧ u.getReg .x29 = nodesPayloadWord nodes 3 ∧
      RegsPreserved [.x5, .x7, .x28, .x29, .x30] s2 u ∧ (∀ a, u.getMem a = s2.getMem a) := by
    cases rNext with
    | none =>
      have ptr1 : s1.getReg .x18 = 0#64 := (rg1 .x18 (by decide)).trans hrn
      have p2 : s2.pc = base + BitVec.ofNat 64 (4 * 95) := by
        simp only [s2, SymState.toState_pc, bboSymLfChk.res, E.eval, CmpOp.eval, ptr1,
          beq_self_eq_true, ↓reduceIte]; decide
      have step := symRun_reloc leafZeroRun rfl (bboSub 95 2 (by omega)) s2 p2 trivial
      let u := leafZeroRun.res.st.toState s2
        (leafZeroRun.res.pc.eval s2 + (base + BitVec.ofNat 64 (4 * 95) - 0x1000#64))
      have kept : RegsPreserved [.x5, .x7, .x28, .x29, .x30] s2 u := SymState.regsPreserved rfl s2 _
      refine ⟨2, u, by decide, step, ?_, ?_, ?_, ?_, kept, SymState.memEq_of_nil rfl s2 _⟩
      · simp only [u, SymState.toState_pc, leafZeroRun.res, E.eval]; decide
      · have kept5 : RegsPreserved [.x28, .x29] s2 u := SymState.regsPreserved rfl s2 _
        rw [kept5 .x5 (by decide), rg2 .x5 (by decide), hdr1]
        exact packHdr0_bgsLeaf_none layer leaf gEnd hl (by omega)
      · rfl
      · rfl
    | some rs =>
      obtain ⟨len, hptr, nonzero, al, lo, hi, roots⟩ := hrn
      have ptr1 : s1.getReg .x18 = ptr := (rg1 .x18 (by decide)).trans hptr
      have p2 : s2.pc = base + BitVec.ofNat 64 (4 * 84) := by
        simp only [s2, SymState.toState_pc, bboSymLfChk.res, E.eval, CmpOp.eval, ptr1,
          beq_false_of_ne nonzero, Bool.false_eq_true, ↓reduceIte]; decide
      let idx := (owner % 4) * 32 + leaf
      have hidx : idx < 128 := by unfold idx; omega
      have addr2 : s2.getReg .x18 = ptr := (rg2 .x18 (by decide)).trans ptr1
      have gp2 : s2.getReg .x3 = BitVec.ofNat 64 owner :=
        (rg2 .x3 (by decide)).trans ((rg1 .x3 (by decide)).trans hgp)
      have lf2 : s2.getReg .x22 = BitVec.ofNat 64 leaf :=
        (rg2 .x22 (by decide)).trans ((rg1 .x22 (by decide)).trans hs6)
      have hd2 : s2.getReg .x5 = hdr := (rg2 .x5 (by decide)).trans hdr1
      have sh5 : (5#64 : Word).toNat % 64 = 5 := rfl
      have sh41 : (41#64 : Word).toNat % 64 = 41 := rfl
      have scale : BitVec.ofNat 64 ((owner % 4) * 32 + leaf) <<< 5 = BitVec.ofNat 64 (32 * idx) := by
        rw [bv_ofNat_shl]; change BitVec.ofNat 64 (idx * 32) = _; rw [Nat.mul_comm]
      have ix := nextOwnerWord owner leaf hlf
      have valid : bboSymLfNext.res.obligs s2 := by
        simp only [Result.obligs, bboSymLfNext.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
          addr2, gp2, lf2, sh5, ix, scale]
        have space : ptr.toNat + 4096 ≤ MEMORY_BYTES := by unfold MEMORY_BYTES; omega
        exact ⟨nodeArray_accessValid al space hidx (off := 16) rfl (by omega),
          nodeArray_accessValid al space hidx (off := 8) rfl (by omega),
          by simpa using nodeArray_accessValid al space hidx (off := 0) rfl (by omega)⟩
      have step := symRun_reloc bboSymLfNext bboIndepLfNext (bboSub 84 11 (by omega)) s2 p2 valid
      let u := bboSymLfNext.res.st.toState s2
        (bboSymLfNext.res.pc.eval s2 + (base + BitVec.ofNat 64 (4 * 84) - 0x1000#64))
      have near : ∀ off ≤ 16, s2.getMem (ptr + BitVec.ofNat 64 (32 * idx + off)) =
          s.getMem (ptr + BitVec.ofNat 64 (32 * idx + off)) := fun off hoff => by
        have addr : (ptr + BitVec.ofNat 64 (32 * idx + off)).toNat = ptr.toNat + (32 * idx + off) :=
          bv_add_small_toNat (by omega)
        refine (mem2 _).trans (mem1 _ ?_)
        intro r hr
        simp at hr
        subst hr
        right
        rw [addr]
        omega
      obtain ⟨low, high, top⟩ := roots idx (by omega)
      have low2 : s2.getMem (ptr + BitVec.ofNat 64 (32 * idx)) =
          nodeLo0 (merkleNodeOf (rs.getD idx 0)) := by
        simpa only [Nat.add_zero] using (near 0 (by decide)).trans low
      have high2 : s2.getMem (ptr + BitVec.ofNat 64 (32 * idx) + 8#64) =
          nodeLo1 (merkleNodeOf (rs.getD idx 0)) := by
        rw [BitVec.add_assoc, show (8#64 : Word) = BitVec.ofNat 64 8 by rfl, bv_ofNat_add]
        exact (near 8 (by decide)).trans high
      have top2 : s2.getMem (ptr + BitVec.ofNat 64 (32 * idx) + 16#64) =
          BitVec.ofNat 64 (nodeHiBit (merkleNodeOf (rs.getD idx 0))) := by
        rw [BitVec.add_assoc, show (16#64 : Word) = BitVec.ofNat 64 16 by rfl, bv_ofNat_add]
        exact (near 16 (by decide)).trans top
      refine ⟨11, u, by decide, step, ?_, ?_, ?_, ?_, SymState.regsPreserved bboPresLfNext s2 _,
        SymState.memEq_of_nil rfl s2 _⟩
      · simp only [u, SymState.toState_pc, bboSymLfNext.res, E.eval]; decide
      · simp only [u, SymState.toState_getReg, bboSymLfNext.res, RegFile.get, E.eval, BinOp.eval,
          hd2, addr2, gp2, lf2, sh5, ix, scale, sh41, top2]
        exact packHdr0_bgsLeaf_some layer leaf gEnd (merkleNodeOf (rs.getD idx 0)) hl (by omega)
      · simp only [u, SymState.toState_getReg, bboSymLfNext.res, RegFile.get, E.eval, BinOp.eval,
          addr2, gp2, lf2, sh5, ix, scale, BitVec.add_zero, low2]; rfl
      · simp only [u, SymState.toState_getReg, bboSymLfNext.res, RegFile.get, E.eval, BinOp.eval,
          addr2, gp2, lf2, sh5, ix, scale, high2]; rfl
  obtain ⟨k, u, hk, st3, pu, hd, lo, hi, rgu, memu⟩ := path
  have bufu : u.getReg .x6 = ADDR_HBUF := (rgu .x6 (by decide)).trans ((rg2 .x6 (by decide)).trans buf1)
  have valid : bboSymLfHash.res.obligs u := by
    simp only [Result.obligs, bboSymLfHash.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, bufu, ADDR_HBUF]; decide
  have st4 := symRun_reloc bboSymLfHash bboIndepLfHash (bboSub 97 8 (by omega)) u pu valid
  let t := bboSymLfHash.res.st.toState u
    (bboSymLfHash.res.pc.eval u + (base + BitVec.ofNat 64 (4 * 97) - 0x1000#64))
  have t10 : t.getReg .x10 = ADDR_HBUF := rfl
  have t11 : t.getReg .x11 = 64#64 := rfl
  have t12 : t.getReg .x12 = ADDR_HOUT := rfl
  have memt : MemEqOutside [(0x1000, 0x1040)] u t := by
    apply SymState.memEqOutside u _
    intro kv hkv a ha
    have out := ha (0x1000, 0x1040) (by simp)
    simp only [bboSymLfHash.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl <;>
      (simp only [Addr.eval, E.eval, bufu, ADDR_HBUF]; intro heq; rw [heq] at out; simp at out)
  have rgt : RegsPreserved [.x5, .x10, .x11, .x12] u t := SymState.regsPreserved bboPresLfHash u _
  have rg12 : RegsPreserved [.x5, .x6, .x7] s s2 := rg1.trans rg2 (fun _ h => h) (by decide)
  have rg : RegsPreserved [.x5, .x6, .x7, .x28, .x29, .x30] s u := rg12.trans rgu (by decide) (by decide)
  refine ⟨13 + 1 + k + 8, t, by omega, Steps.of_eq (((st1.trans st2).trans st3).trans st4) rfl rfl,
    ?_, rfl, t12, hashArgumentsValid_of t ADDR_HBUF ADDR_HOUT 1 t10 t11 t12 le_rfl
      (by decide) (by decide) (by decide) (by decide), ?_, rg.trans rgt (by decide) (by decide),
    ((mem1.trans (memEq_all mem2)).trans (memEq_all memu)).trans memt⟩
  · simp only [t, SymState.toState_pc, bboSymLfHash.res, E.eval]; decide
  · rw [hashInput_eq_mkQuery t ADDR_HBUF 1 le_rfl t10 t11 (by decide) (by decide)]
    unfold wireBgsLeaf wireCircuit
    change mkQuery 1 (by decide) _ = mkQuery 1 (by decide) _
    apply mkQuery_congr
    intro j hj
    have all : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
    have offset0 : 4096#64 + BitVec.ofNat 64 (8 * 0) = 4096#64 := rfl
    have offset1 : 4096#64 + BitVec.ofNat 64 (8 * 1) = 4104#64 := rfl
    have offset2 : 4096#64 + BitVec.ofNat 64 (8 * 2) = 4112#64 := rfl
    have offset3 : 4096#64 + BitVec.ofNat 64 (8 * 3) = 4120#64 := rfl
    have offset4 : 4096#64 + BitVec.ofNat 64 (8 * 4) = 4128#64 := rfl
    have offset5 : 4096#64 + BitVec.ofNat 64 (8 * 5) = 4136#64 := rfl
    have offset6 : 4096#64 + BitVec.ofNat 64 (8 * 6) = 4144#64 := rfl
    have offset7 : 4096#64 + BitVec.ofNat 64 (8 * 7) = 4152#64 := rfl
    rcases all with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [t, SymState.toState_getMem, bboSymLfHash.res, memEval, Addr.eval, E.eval, bufu, ADDR_HBUF,
        offset0, offset1, offset2, offset3, offset4, offset5, offset6, offset7, BitVec.reduceAdd, BitVec.reduceEq, BitVec.add_zero, ↓reduceIte, Nat.reduceEqDiff, memu, mem2,
        hd, lo, hi, words1.1, words1.2.1, words1.2.2.1, words1.2.2.2.1, words1.2.2.2.2]
    all_goals cases rNext <;> rfl

/-- The guarded leaf always feeds a hash. -/
private def leafTail (pos layer owner leaf : Nat) (rNext : Option (List (BitVec 256)))
    (gpair : Node × Option Node) : OracleComp HashSpec (Node × Option Node) := do
  let ans ← hQuery (wireBgsLeaf pos 0 layer owner leaf gpair.1
    (rNext.map fun rs => merkleNodeOf (rs.getD ((owner % 4) * 32 + leaf) 0)))
  pure (chainNodeOf ans, gpair.2)

/-- Non-dependent unfolding of `bgsLeafOneM` (cheap: per-constructor `rfl`). -/
private theorem bgsLeafOneM_eq (pos layer owner leaf : Nat) (rNext : Option (List (BitVec 256)))
    (targetLeaf : Option Nat) (cw : Option BgsDigits) (sd : Node) :
    bgsLeafOneM pos layer owner leaf rNext targetLeaf cw sd = (do
      let gpair ← bgsGuardWithSave pos layer owner BGS_L leaf (bgsCap BGS_L) (leafSaveE leaf targetLeaf cw) sd
      leafTail pos layer owner leaf rNext gpair) := by
  cases targetLeaf with
  | none => cases rNext <;> rfl
  | some tl =>
    cases cw with
    | none => cases rNext <;> rfl
    | some d => cases rNext <;> rfl

/-- Exact lockstep simulation of one BGS owner leaf (`idx 50..104`) against `Scheme.bgsLeafOneM`. -/
theorem bboLeafOne_spec
    (pos layer owner leaf : Nat)
    (rNext : Option (List (BitVec 256))) (rNextPtr : Word)
    (targetLeaf : Option Nat) (cw : Option BgsDigits) (sd : Node) (sp1 : Word)
    (hl : layer < 9) (hlf : leaf < 32) (hsd_hi : nodeHi sd = false)
    (hsp_al : sp1.toNat % 8 = 0) (hsp_lo : 0x9000 ≤ sp1.toNat) (hsp_hi : sp1.toNat ≤ MEMORY_BYTES)
    (s : MachineState)
    (hpc : s.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 50))
    (hsp : s.getReg .x2 = sp1)
    (hgp : s.getReg .x3 = BitVec.ofNat 64 owner)
    (hs0 : s.getReg .x8 = BitVec.ofNat 64 layer)
    (hs1 : s.getReg .x9 = BitVec.ofNat 64 (bgsWord1 pos 0 owner))
    (hs6 : s.getReg .x22 = BitVec.ofNat 64 leaf)
    (ha4 : s.getReg .x14 = nodeLo0 sd)
    (ha5 : s.getReg .x15 = nodeLo1 sd)
    (hccap : CCapAt s)
    (hrn : match rNext with
      | none => s.getReg .x18 = 0#64
      | some rs =>
          rs.length = 128 ∧ s.getReg .x18 = rNextPtr ∧ rNextPtr ≠ 0#64 ∧
          rNextPtr.toNat % 8 = 0 ∧ 0x6000 ≤ rNextPtr.toNat ∧ rNextPtr.toNat + 4096 ≤ 0x8000 ∧
          RootArrayAt s rNextPtr rs)
    (htgt : match (generalizing := false) targetLeaf with
      | none => s.getReg .x19 = 0xffffffffffffffff#64
      | some tl =>
          tl < 32 ∧ s.getReg .x19 = BitVec.ofNat 64 tl ∧
          (∃ d, cw = some d ∧ (∀ j : Fin 6, (d j).val ≤ bgsCap j.val) ∧ BgsDigitsAt s d)) :
    SimRun signImage s (bgsLeafOneM pos layer owner leaf rNext targetLeaf cw sd) 400
      (fun t res cost =>
        t.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 110) ∧
        t.getReg .x14 = nodeLo0 res.1 ∧
        t.getReg .x15 = nodeLo1 res.1 ∧
        t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit res.1) ∧
        t.getReg .x24 = 0#64 ∧
        t.getReg .x25 = BitVec.ofNat 64 leaf ∧
        RegsPreserved bboLeafClob s t ∧
        (if targetLeaf = some leaf then
            ∃ m, res.2 = some m ∧ NarrAt t layer m ∧
            MemEqOutside (narrRange layer :: bgsEdgeGuardMem sp1) s t
          else
            res.2 = none ∧ MemEqOutside (bgsEdgeGuardMem sp1) s t) ∧
        cost.steps ≤ 400 ∧
        cost.cycles ≤ 1800 ∧
        cost.blocks = 9 + leafHashBlocks rNext ∧
        cost.calls = 9 + leafHashBlocks rNext) := by
  obtain ⟨k0, s1, hk0_le, hst0, hs1_pc, hs1_ra, hs1_10, hs1_11, hs1_12, hs1_14, hs1_15, hs1_16,
    hs1_sv, hregs0, hmem0⟩ :=
    bboLeafPreGuard_spec pos layer owner leaf targetLeaf cw sd (by omega) hlf hsd_hi
      s hpc hs0 hs1 hs6 ha4 ha5 hccap htgt
  have hsave_eg : match (generalizing := false) leafSaveE leaf targetLeaf cw with
      | none => s1.getReg .x13 = 0xffffffffffffffff#64
      | some v =>
          v ≤ bgsCap BGS_L ∧ s1.getReg .x13 = BitVec.ofNat 64 v ∧
          s1.getReg .x17 = BitVec.ofNat 64 layer ∧ layer < N_NARR := by
    revert hs1_sv
    cases leafSaveE leaf targetLeaf cw with
    | none => exact id
    | some v => intro h; exact ⟨h.1, h.2.1, h.2.2, by unfold N_NARR; omega⟩
  have hs1_sp : s1.getReg .x2 = sp1 := by rw [hregs0 .x2 (by decide), hsp]
  have hEG := bgsEdgeGuard_clean pos layer owner BGS_L leaf (bgsCap BGS_L) layer
    (leafSaveE leaf targetLeaf cw) sd
    (by omega) (by omega) (by decide) (by decide) s1 hs1_pc
    (by rw [hs1_sp]; exact hsp_al) (by rw [hs1_sp]; omega) (by rw [hs1_sp]; exact hsp_hi)
    hs1_10 hs1_11 hs1_12 hs1_14 hs1_15 hs1_16 hsave_eg
  have hRun1 := SimRun.steps_then hst0 hEG
  rw [bgsLeafOneM_eq]
  refine (SimRun.bind
    (ideal₂ := leafTail pos layer owner leaf rNext)
    (m₂ := 54)
    (P₂ := fun _ gpair _ t res c2 =>
      t.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 110) ∧
      t.getReg .x14 = nodeLo0 res.1 ∧
      t.getReg .x15 = nodeLo1 res.1 ∧
      t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit res.1) ∧
      t.getReg .x24 = 0#64 ∧
      t.getReg .x25 = BitVec.ofNat 64 leaf ∧
      res.2 = gpair.2 ∧
      RegsPreserved bboLeafClob s t ∧
      (if targetLeaf = some leaf then
          ∃ m, res.2 = some m ∧ NarrAt t layer m ∧
          MemEqOutside (narrRange layer :: bgsEdgeGuardMem sp1) s t
        else
          res.2 = none ∧ MemEqOutside (bgsEdgeGuardMem sp1) s t) ∧
      c2.steps ≤ 54 ∧
      c2.cycles ≤ 185 ∧
      c2.blocks = leafHashBlocks rNext ∧
      c2.calls = leafHashBlocks rNext)
    hRun1 (fun u1 gpair _ ⟨cEG, ⟨hu1_pc, hu1_14, hu1_15, hu1_16, hregsEG, hmemEG, _, _, _, _⟩, _, _⟩ _ => by
      have hu1_pc' : u1.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 70) := by
        rw [hu1_pc, hs1_ra]; exact bv_and_not1_even (by decide)
      have hregs_s_u1 : RegsPreserved bboLeafClob s u1 :=
        hregs0.trans hregsEG (by decide) (by decide)
      rw [hs1_sp] at hmemEG
      have hmEG_s1_u1 : MemEqOutside (narrRange layer :: bgsEdgeGuardMem sp1) s1 u1 := by
        cases hse : leafSaveE leaf targetLeaf cw with
        | none => rw [hse] at hmemEG; exact memEq_cons hmemEG.2
        | some v => rw [hse] at hmemEG; obtain ⟨_, _, _, hme⟩ := hmemEG; exact hme
      have hu1_22 : u1.getReg .x22 = BitVec.ofNat 64 leaf := by rw [hregs_s_u1 .x22 (by decide), hs6]
      -- shared `NARR` / memory frame of the tail (`u1 → t` only touches `HBUF`, `HOUT`)
      have hnarr_fin : ∀ t : MachineState, MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220)] u1 t →
          (if targetLeaf = some leaf then
              ∃ m, gpair.2 = some m ∧ NarrAt t layer m ∧
              MemEqOutside (narrRange layer :: bgsEdgeGuardMem sp1) s t
            else
              gpair.2 = none ∧ MemEqOutside (bgsEdgeGuardMem sp1) s t) := by
        intro t hmem_u1_t
        have hm_u1_t_eg : MemEqOutside (narrRange layer :: bgsEdgeGuardMem sp1) u1 t :=
          memEq_sub hmem_u1_t (fun x hx => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
            rcases hx with rfl | rfl
            · exact ⟨(0x1000, 0x1040), by simp [bgsEdgeGuardMem], le_rfl, le_rfl⟩
            · exact ⟨(0x1200, 0x1220), by simp [bgsEdgeGuardMem], le_rfl, le_rfl⟩)
        have hm_s_t : MemEqOutside (narrRange layer :: bgsEdgeGuardMem sp1) s t :=
          ((memEq_all hmem0).trans hmEG_s1_u1).trans hm_u1_t_eg
        by_cases htl_eq : targetLeaf = some leaf
        · subst htl_eq
          rcases htgt with ⟨_, _, d, hcw, _, _⟩
          simp only [↓reduceIte]
          simp only [leafSaveE, hcw, ↓reduceIte] at hmemEG
          rcases hmemEG with ⟨m, hm_eq, hsig_u1, _⟩
          refine ⟨m, hm_eq, narrAt_keep (by unfold N_NARR; omega) hmem_u1_t (fun r hr => by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
            rcases hr with rfl | rfl <;> (dsimp only) <;> omega) hsig_u1, hm_s_t⟩
        · simp only [htl_eq, ↓reduceIte]
          have hse_none : leafSaveE leaf targetLeaf cw = none := by
            cases htl : targetLeaf with
            | none => rfl
            | some tl =>
              have hne : tl ≠ leaf := fun h => htl_eq (by rw [htl, h])
              cases cw <;> simp [leafSaveE, hne]
          rw [hse_none] at hmemEG
          rcases hmemEG with ⟨hm_eq, hmem_s1_u1⟩
          have hmem_s_t : MemEqOutside (bgsEdgeGuardMem sp1) s t := fun a ha => by
            rw [hmem_u1_t a (fun r hr => by
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
                  rcases hr with rfl | rfl
                  · exact ha (0x1000, 0x1040) (by simp [bgsEdgeGuardMem])
                  · exact ha (0x1200, 0x1220) (by simp [bgsEdgeGuardMem])),
                hmem_s1_u1 a ha, hmem0 a]
          exact ⟨hm_eq, hmem_s_t⟩
      have hu1_rn : match (generalizing := false) rNext with
        | none => u1.getReg .x18 = 0#64
        | some rs => rs.length = 128 ∧ u1.getReg .x18 = rNextPtr ∧ rNextPtr ≠ 0#64 ∧
          rNextPtr.toNat % 8 = 0 ∧ 0x6000 ≤ rNextPtr.toNat ∧ rNextPtr.toNat + 4096 ≤ 0x8000 ∧
          RootArrayAt u1 rNextPtr rs := by
        cases rNext with
        | none => exact (hregs_s_u1 .x18 (by decide)).trans hrn
        | some rs =>
          rcases hrn with ⟨hlr, h18, hne, hal, hlo, hhi, hna⟩
          refine ⟨hlr, by rw [hregs_s_u1 .x18 (by decide), h18], hne, hal, hlo, hhi, fun i hi => ?_⟩
          have hkeep_na : ∀ off ≤ 16,
              u1.getMem (rNextPtr + BitVec.ofNat 64 (32 * i + off)) =
              s.getMem (rNextPtr + BitVec.ofNat 64 (32 * i + off)) := fun off hoff => by
            have ha_nat : (rNextPtr + BitVec.ofNat 64 (32 * i + off)).toNat = rNextPtr.toNat + 32 * i + off := by
              rw [bv_add_small_toNat (by have := rNextPtr.isLt; omega)]; omega
            rw [hmEG_s1_u1 _ (fun r hr => by
              simp only [narrRange, bgsEdgeGuardMem, List.mem_cons, List.not_mem_nil, or_false] at hr
              rw [ha_nat]; rcases hr with rfl | rfl | rfl | rfl <;> (dsimp only) <;> omega), hmem0]
          have horig := hna i hi
          exact ⟨by simpa using (hkeep_na 0 (by omega)).trans horig.1,
                 (hkeep_na 8 (by omega)).trans horig.2.1,
                 (hkeep_na 16 (by omega)).trans horig.2.2⟩
      obtain ⟨kP, u2, hkP_le, hstP, hu2_pc, hu2_5, hu2_12, hval, hq, hregsP, hmemP⟩ :=
        bboLeafPack_spec pos layer owner leaf gpair.1 rNext rNextPtr (by omega) hlf u1 hu1_pc'
          (by rw [hregs_s_u1 .x3 (by decide), hgp])
          (by rw [hregs_s_u1 .x8 (by decide), hs0])
          (by rw [hregs_s_u1 .x9 (by decide), hs1]) hu1_22 hu1_14 hu1_15 hu1_16 hu1_rn
      have hfEc : fetch signImage u2 = some (.base .ECALL) := by
        rw [CodeAt.fetch_at codeAt_bgsBuildOwner_sign 105 0x00000073#32 bboEcallLeaf u2 hu2_pc, decode_ecall]
      have hHash := SimRun.steps_then hstP (SimRun.of_hash hfEc hu2_5 hval hq)
      have hPost := SimRun.then_exists
        (Q := fun w ans _ t =>
          t.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 110) ∧
          t.getReg .x14 = nodeLo0 (chainNodeOf ans) ∧
          t.getReg .x15 = nodeLo1 (chainNodeOf ans) ∧
          t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit (chainNodeOf ans)) ∧
          t.getReg .x24 = 0#64 ∧
          t.getReg .x25 = BitVec.ofNat 64 leaf ∧
          RegsPreserved bboRedClob w t ∧
          (∀ a, t.getMem a = w.getMem a))
        (k := 19) (cyc := 22) hHash
        (fun w ans _ ⟨_, ⟨hw_eq, _⟩, _, _⟩ _ => by
          subst hw_eq
          have hpcW : (writeHash u2 ans).pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 106) := by
            rw [writeHash_pc, hu2_pc]; decide
          have hww := writeHash_getMem_words u2 ans
          rw [hu2_12] at hww
          exact bboLfRed_spec ans leaf (writeHash u2 ans) hpcW
            (by rw [writeHash_regsPreserved [] u2 ans .x22 (by simp), hregsP .x22 (by decide), hu1_22])
            hww.1 hww.2.1 hww.2.2.1)
      rw [show leafTail pos layer owner leaf rNext gpair =
          (fun ans => (chainNodeOf ans, gpair.2)) <$>
            hQuery (wireBgsLeaf pos 0 layer owner leaf gpair.1
              (rNext.map fun rs => merkleNodeOf (rs.getD ((owner % 4) * 32 + leaf) 0))) by
        unfold leafTail
        rw [map_eq_bind_pure_comp]
        rfl]
      refine (SimRun.map (fun ans => (chainNodeOf ans, gpair.2)) hPost).conseq (m₂ := 54) (by omega) ?_
      rintro t res c2 ⟨ans, ⟨w, c2a, ⟨cH, ⟨rfl, rfl⟩, _, rfl⟩, _,
        ⟨htpc, ht14, ht15, ht16, ht24, ht25, hregsPost, hmemPost⟩, rfl⟩, rfl⟩ _
      have hmem_u1_t : MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220)] u1 t := fun a ha => by
        have h1 := ha (0x1000, 0x1040) (by simp)
        have h2 := ha (0x1200, 0x1220) (by simp)
        rw [hmemPost a,
          writeHash_getMem_ne u2 ans a
            (by rw [hu2_12]; intro h; rw [h] at h2; simp [ADDR_HOUT] at h2)
            (by rw [hu2_12]; intro h; rw [h] at h2; simp [ADDR_HOUT] at h2)
            (by rw [hu2_12]; intro h; rw [h] at h2; simp [ADDR_HOUT] at h2)
            (by rw [hu2_12]; intro h; rw [h] at h2; simp [ADDR_HOUT] at h2),
          hmemP a (fun r hr => by simp at hr; rwa [hr])]
      have hregs_u1_t : RegsPreserved bboLeafClob u1 t :=
        (hregsP.trans (c := [.x5, .x6, .x7, .x10, .x11, .x12, .x28, .x29, .x30])
          (writeHash_regsPreserved [] u2 ans) (by decide) (by simp)).trans
          hregsPost (by decide) (by decide)
      exact ⟨htpc, ht14, ht15, ht16, ht24, ht25, rfl,
        hregs_s_u1.trans hregs_u1_t (fun _ h => h) (fun _ h => h), hnarr_fin t hmem_u1_t,
        by simp [ExecCost.add, blocks_wireBgsLeaf]; omega,
        by simp [ExecCost.add, blocks_wireBgsLeaf, ORACLE_QUERY_RISCV_CYCLES]; omega,
        by simp [ExecCost.add, blocks_wireBgsLeaf, leafHashBlocks],
        by simp [ExecCost.add, leafHashBlocks]⟩)).conseq (m₂ := 400) (by simp [bgsCap, BGS_L]; omega) ?_
  rintro t res cost ⟨u1, gpair, c1, c2, ⟨cEG, ⟨_, _, _, _, _, _, hcEG_st, hcEG_cy, hcEG_bl, hcEG_ca⟩, _, rfl⟩, _,
    ⟨htpc, ht14, ht15, ht16, ht24, ht25, _, hregs, hmem, hc2_st, hc2_cy, hc2_bl, hc2_ca⟩, _, rfl⟩ _
  refine ⟨htpc, ht14, ht15, ht16, ht24, ht25, hregs, hmem, ?_, ?_, ?_, ?_⟩
  · simp only [ExecCost.add]; simp only [bgsCap, BGS_L] at hcEG_st; omega
  · simp only [ExecCost.add]; simp only [bgsCap, BGS_L] at hcEG_cy; omega
  · simp only [ExecCost.add, hcEG_bl, hc2_bl, bgsCap, BGS_L] <;> omega
  · simp only [ExecCost.add, hcEG_ca, hc2_ca, bgsCap, BGS_L] <;> omega

end ShrincsGolfCandidate.Bgs4.Machine.BgsOwnerHelpers
