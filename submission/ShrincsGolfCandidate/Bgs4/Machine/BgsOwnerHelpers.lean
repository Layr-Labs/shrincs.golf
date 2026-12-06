import ShrincsGolfCandidate.Bgs4.Scheme
import ShrincsGolfCandidate.Bgs4.Machine.Base
import ShrincsGolfCandidate.Bgs4.Machine.BgsOwnerEdge
import ShrincsGolfCandidate.Bgs4.Machine.BgsOwnerBase

/-!
# `S = 2,883 B` `bgs_build_owner` leaf sub-proof (`BgsOwnerHelpers.lean`)

`bboLeafOne_spec` (`idx 50..108`): lockstep simulation of one owner leaf against `Scheme.bgsLeafOneM`:
leaf guard (`bgs_edge_guard`, depth `5`, `cap = 8`, `thr = 1`: step `0` `step1NodeOf`, steps `1..7`
`chainNodeOf`; mid node saved at `NARR[layer]`), then
- layers `0..7` (`R_next ≠ 0`): butterfly leaf combine `wireBgsLeaf` (next-layer root read as `merkleNodeOf` from
  `R_next[leaf + 32 * (owner % 4)]`) and `hout_red(57)`, so `a4..a6 = chainNodeOf ans`;
- bottom layer (`R_next = 0`): `beqz s2, bbo_lf_done` skips the combine, so `a4..a6` keeps the guard top
  (bottom-leaf = guard-top, no query).
Bounds: `steps ≤ 344`, `cycles ≤ 1532`, `blocks = calls = 8 + leafHashBlocks rNext`.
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

/-- Phase 2a: `idx 50..69` prepares arguments for `bgs_edge_guard` (`depth = 5, cap = 8`)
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
  -- 2. lbu a2, 5(t0) at idx 62 (1 step)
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
      -- 4b. lbu a3, 5(t0) at idx 67 (1 step)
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

private theorem bbo_ownMod4 (pos owner : Nat) :
    (BitVec.ofNat 64 (bgsWord1 pos 0 owner) >>> 48) &&& 3#64 = BitVec.ofNat 64 (owner % 4) := by
  have hw := bgsWord1_lt pos 0 owner
  have hshr : BitVec.ofNat 64 (bgsWord1 pos 0 owner) >>> 48 = BitVec.ofNat 64 (owner % 2 ^ 16) := by
    apply BitVec.eq_of_toNat_eq
    have hp : pos % 2 ^ 40 < 2 ^ 48 := lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (by decide)
    have ho : owner % 2 ^ 16 < 2 ^ 64 := lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (by decide)
    simp only [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hw, Nat.mod_eq_of_lt ho]
    unfold bgsWord1
    rw [show 0 % 2 ^ 8 * 2 ^ 40 = 0 by simp, Nat.add_zero, Nat.shiftRight_eq_div_pow,
        Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hp, Nat.zero_add]
  rw [hshr]
  apply BitVec.eq_of_toNat_eq
  have ho : owner % 2 ^ 16 < 2 ^ 64 := lt_of_lt_of_le (Nat.mod_lt _ (by decide)) (by decide)
  have hm4 : owner % 4 < 2 ^ 64 := lt_trans (Nat.mod_lt _ (by decide)) (by decide)
  rw [BitVec.toNat_and, show (3#64 : Word).toNat = 2 ^ 2 - 1 from rfl, BitVec.toNat_ofNat,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt ho, Nat.mod_eq_of_lt hm4, Nat.and_two_pow_sub_one_eq_mod]
  omega

private theorem bbo_bf_offset (pos owner leaf : Nat) :
    ((BitVec.ofNat 64 leaf + (((BitVec.ofNat 64 (bgsWord1 pos 0 owner) >>> 48) &&& 3#64) <<< 5)) <<< 5) =
      BitVec.ofNat 64 (32 * (leaf + 32 * (owner % 4))) := by
  rw [bbo_ownMod4, bv_ofNat_shl, bv_ofNat_add, bv_ofNat_shl]
  congr 1; omega

/-- Nodes passed to `wireBgsLeaf` (`[gEnd]` on layer 8, `[gEnd, nextNd]` on layers `0..7`). -/
private def leafPackNds (gEnd : Node) (owner leaf : Nat) (rNext : Option (List (BitVec 256))) : List Node :=
  match rNext.map (fun rs => merkleNodeOf (rs.getD (leaf + 32 * (owner % 4)) 0)) with
  | none => [gEnd]
  | some nr => [gEnd, nr]

/-- Phase 2b (all 9 layers): `idx 70..106` (`LfPre`, `LfChk`, `LfNext`/`LfNoChild`, `LfHash`)
    packs `wireBgsLeaf pos 0 layer owner leaf gEnd (rNext.map ...)` into `ADDR_HBUF`
    and stops at the `ecall` (`idx 106`). -/
private theorem bboLeafPack_spec
    (pos layer owner leaf : Nat) (gEnd : Node)
    (rNext : Option (List (BitVec 256))) (rNextPtr : Word)
    (hl : layer < 16) (hlf : leaf < 32)
    (s : MachineState)
    (hpc : s.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 70))
    (hs0 : s.getReg .x8 = BitVec.ofNat 64 layer)
    (hs1 : s.getReg .x9 = BitVec.ofNat 64 (bgsWord1 pos 0 owner))
    (hs6 : s.getReg .x22 = BitVec.ofNat 64 leaf)
    (ha4 : s.getReg .x14 = nodeLo0 gEnd)
    (ha5 : s.getReg .x15 = nodeLo1 gEnd)
    (ha6 : s.getReg .x16 = BitVec.ofNat 64 (nodeHiBit gEnd))
    (hrn : match rNext with
      | none => s.getReg .x18 = 0#64
      | some rs =>
          rs.length = 128 ∧ s.getReg .x18 = rNextPtr ∧ rNextPtr ≠ 0#64 ∧
          rNextPtr.toNat % 8 = 0 ∧ 0x6000 ≤ rNextPtr.toNat ∧ rNextPtr.toNat + 4096 ≤ 0x8000 ∧
          RootArrayAt s rNextPtr rs) :
    ∃ k t,
      k ≤ 34 ∧
      Steps signImage s k k t ∧
      t.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 106) ∧
      t.getReg .x5 = 0#64 ∧
      t.getReg .x10 = ADDR_HBUF ∧
      t.getReg .x11 = 64#64 ∧
      t.getReg .x12 = ADDR_HOUT ∧
      hashArgumentsValid t = true ∧
      hashInput t = wireBgsLeaf pos 0 layer owner leaf gEnd
        (rNext.map fun rs => merkleNodeOf (rs.getD (leaf + 32 * (owner % 4)) 0)) ∧
      RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x28, .x29, .x30] s t ∧
      MemEqOutside [(0x1000, 0x1040)] s t := by
  -- 0. bboBlkLfPre (idx 70..83): header + HBUF[8..32), zero HBUF[48..64)
  have hobl0 : bboSymLfPre.res.obligs s := by
    simp only [Result.obligs, bboSymLfPre.res, Oblig.all]
  have hst0 := symRun_reloc bboSymLfPre bboIndepLfPre (bboSub 70 13 (by omega)) s hpc hobl0
  set s0 := bboSymLfPre.res.st.toState s
    (bboSymLfPre.res.pc.eval s + (SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 70) - 0x1000#64))
  have hpc0 : s0.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 83) := by
    simp only [s0, SymState.toState_pc, bboSymLfPre.res, E.eval]; decide
  have hr0 : RegsPreserved [.x5, .x6, .x7] s s0 := SymState.regsPreserved bboPresLfPre s _
  have hm0 : MemEqOutside [(0x1000, 0x1040)] s s0 := by
    apply SymState.memEqOutside s _
    intro kv hkv a ha
    have h1 := ha (0x1000, 0x1040) (by simp)
    simp only [bboSymLfPre.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl | rfl <;>
      (dsimp only [Addr.eval, E.eval]; intro heq; rw [heq] at h1; simp at h1)
  have hs0_5 : s0.getReg .x5 = (((1024#64 ||| (BitVec.ofNat 64 layer <<< 12)) |||
      (BitVec.ofNat 64 leaf <<< 16)) ||| (BitVec.ofNat 64 (nodeHiBit gEnd) <<< 40)) := by
    simp only [s0, SymState.toState_getReg, bboSymLfPre.res, RegFile.get, E.eval, BinOp.eval, hs0, hs6, ha6]; rfl
  have hs0_6 : s0.getReg .x6 = ADDR_HBUF := by
    simp only [s0, SymState.toState_getReg, bboSymLfPre.res, RegFile.get, E.eval, ADDR_HBUF]
  have hs0_m : s0.getMem (ADDR_HBUF + 8#64) = BitVec.ofNat 64 (bgsWord1 pos 0 owner) ∧
      s0.getMem (ADDR_HBUF + 16#64) = nodeLo0 gEnd ∧
      s0.getMem (ADDR_HBUF + 24#64) = nodeLo1 gEnd ∧
      s0.getMem (ADDR_HBUF + 48#64) = 0#64 ∧
      s0.getMem (ADDR_HBUF + 56#64) = 0#64 := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      (rw [SymState.toState_getMem]; dsimp only [bboSymLfPre.res, memEval, Addr.eval, E.eval, ADDR_HBUF]
       simp [hs1, ha4, ha5])
  -- 1. bboBlkLfChk (`beqz s2, bbo_no_child` at idx 83)
  have hstC := symRun_reloc bboSymLfChk bboIndepLfChk (bboSub 83 1 (by omega)) s0 hpc0
    (by simp only [Result.obligs, bboSymLfChk.res, Oblig.all])
  set s1 := bboSymLfChk.res.st.toState s0
    (bboSymLfChk.res.pc.eval s0 + (SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 83) - 0x1000#64))
  have hrC : RegsPreserved [] s0 s1 := SymState.regsPreserved bboPresLfChk s0 _
  have hmC : ∀ a, s1.getMem a = s0.getMem a := SymState.memEq_of_nil bboMemNilLfChk s0 _
  have hs1_5 : s1.getReg .x5 = (((1024#64 ||| (BitVec.ofNat 64 layer <<< 12)) |||
      (BitVec.ofNat 64 leaf <<< 16)) ||| (BitVec.ofNat 64 (nodeHiBit gEnd) <<< 40)) := by
    rw [hrC .x5 (by simp), hs0_5]
  have hs1_6 : s1.getReg .x6 = ADDR_HBUF := by rw [hrC .x6 (by simp), hs0_6]
  have hs1_m : s1.getMem (ADDR_HBUF + 8#64) = BitVec.ofNat 64 (bgsWord1 pos 0 owner) ∧
      s1.getMem (ADDR_HBUF + 16#64) = nodeLo0 gEnd ∧
      s1.getMem (ADDR_HBUF + 24#64) = nodeLo1 gEnd ∧
      s1.getMem (ADDR_HBUF + 48#64) = 0#64 ∧
      s1.getMem (ADDR_HBUF + 56#64) = 0#64 := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> rw [hmC]
    · exact hs0_m.1
    · exact hs0_m.2.1
    · exact hs0_m.2.2.1
    · exact hs0_m.2.2.2.1
    · exact hs0_m.2.2.2.2
  -- 2. Branch on `rNext`: `none` → `bboBlkLfNoChild` (`idx 98..100`), `some` → `bboBlkLfNext` (`idx 84..98 → 100`)
  have hmid : ∃ kMid s2,
      kMid ≤ 28 ∧
      Steps signImage s kMid kMid s2 ∧
      s2.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 100) ∧
      s2.getReg .x6 = ADDR_HBUF ∧
      s2.getReg .x5 = packHdr0 TAG_CIRCUIT KIND_BGS_LEAF layer leaf 0 0
        (hiMaskOf (leafPackNds gEnd owner leaf rNext)) ∧
      s2.getMem (ADDR_HBUF + 8#64) = BitVec.ofNat 64 (bgsWord1 pos 0 owner) ∧
      s2.getMem (ADDR_HBUF + 16#64) = nodeLo0 gEnd ∧
      s2.getMem (ADDR_HBUF + 24#64) = nodeLo1 gEnd ∧
      s2.getMem (ADDR_HBUF + 32#64) = nodesPayloadWord (leafPackNds gEnd owner leaf rNext) 2 ∧
      s2.getMem (ADDR_HBUF + 40#64) = nodesPayloadWord (leafPackNds gEnd owner leaf rNext) 3 ∧
      s2.getMem (ADDR_HBUF + 48#64) = 0#64 ∧
      s2.getMem (ADDR_HBUF + 56#64) = 0#64 ∧
      RegsPreserved [.x5, .x6, .x7, .x28, .x29, .x30] s s2 ∧
      MemEqOutside [(0x1000, 0x1040)] s s2 := by
    revert hrn
    cases rNext with
    | none =>
      intro hrn
      have hs0_18 : s0.getReg .x18 = 0#64 := by rw [hr0 .x18 (by decide), hrn]
      have hpc1 : s1.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 98) := by
        simp only [s1, SymState.toState_pc, bboSymLfChk.res, E.eval, CmpOp.eval, hs0_18,
          beq_self_eq_true, ↓reduceIte]; decide
      have hoblZ : bboSymLfNoChild.res.obligs s1 := by
        simp only [Result.obligs, bboSymLfNoChild.res, Oblig.all, Oblig.holds, Addr.eval, E.eval,
          hs1_6, ADDR_HBUF]; decide
      have hstZ := symRun_reloc bboSymLfNoChild bboIndepLfNoChild (bboSub 98 2 (by omega)) s1 hpc1 hoblZ
      set s2 := bboSymLfNoChild.res.st.toState s1
        (bboSymLfNoChild.res.pc.eval s1 + (SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 98) - 0x1000#64))
      have hpc2 : s2.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 100) := by
        simp only [s2, SymState.toState_pc, bboSymLfNoChild.res, E.eval]; decide
      have hrZ : RegsPreserved [] s1 s2 := SymState.regsPreserved bboPresLfNoChild s1 _
      have hmZ : MemEqOutside [(0x1000, 0x1040)] s1 s2 := by
        apply SymState.memEqOutside s1 _
        intro kv hkv a ha
        have h1 := ha (0x1000, 0x1040) (by simp)
        simp only [bboSymLfNoChild.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
        rcases hkv with rfl | rfl <;>
          (dsimp only [Addr.eval, E.eval]; rw [hs1_6]; intro heq; rw [heq] at h1; simp [ADDR_HBUF] at h1)
      have hs2_keep : ∀ off : Word, off ≠ 32#64 → off ≠ 40#64 →
          s2.getMem (ADDR_HBUF + off) = s1.getMem (ADDR_HBUF + off) := by
        intro off h32 h40
        rw [SymState.toState_getMem]; dsimp only [bboSymLfNoChild.res, memEval]
        have hn40 : ADDR_HBUF + off ≠ Addr.eval s1 ⟨some (.reg .x6), 40#64⟩ := by
          dsimp only [Addr.eval, E.eval]; rw [hs1_6]; intro h; exact h40 (by simpa using congrArg (· - ADDR_HBUF) h)
        have hn32 : ADDR_HBUF + off ≠ Addr.eval s1 ⟨some (.reg .x6), 32#64⟩ := by
          dsimp only [Addr.eval, E.eval]; rw [hs1_6]; intro h; exact h32 (by simpa using congrArg (· - ADDR_HBUF) h)
        rw [if_neg hn40, if_neg hn32]
      have hw0 : s2.getReg .x5 = packHdr0 TAG_CIRCUIT KIND_BGS_LEAF layer leaf 0 0 (hiMaskOf [gEnd]) := by
        rw [hrZ .x5 (by simp), hs1_5]
        exact packHdr0_bgsLeaf_none layer leaf gEnd hl (by omega)
      have hw4 : s2.getMem (ADDR_HBUF + 32#64) = nodesPayloadWord [gEnd] 2 := by
        rw [SymState.toState_getMem]; dsimp only [bboSymLfNoChild.res, memEval]
        have hn40 : ADDR_HBUF + 32#64 ≠ Addr.eval s1 ⟨some (.reg .x6), 40#64⟩ := by
          dsimp only [Addr.eval, E.eval]; rw [hs1_6]; decide
        rw [if_neg hn40, if_pos (by dsimp only [Addr.eval, E.eval]; rw [hs1_6])]
        simp [E.eval, nodesPayloadWord]
      have hw5 : s2.getMem (ADDR_HBUF + 40#64) = nodesPayloadWord [gEnd] 3 := by
        rw [SymState.toState_getMem]; dsimp only [bboSymLfNoChild.res, memEval]
        rw [if_pos (by dsimp only [Addr.eval, E.eval]; rw [hs1_6])]
        simp [E.eval, nodesPayloadWord]
      refine ⟨13 + 1 + 2, s2, by omega,
        Steps.of_eq ((hst0.trans hstC).trans hstZ)
          (by have h0 : bboSymLfPre.res.steps = 13 := rfl; have h1 : bboSymLfChk.res.steps = 1 := rfl
              have h2 : bboSymLfNoChild.res.steps = 2 := rfl; omega)
          (by have h0 : bboSymLfPre.res.cycles = 13 := rfl; have h1 : bboSymLfChk.res.cycles = 1 := rfl
              have h2 : bboSymLfNoChild.res.cycles = 2 := rfl; omega),
        hpc2, by rw [hrZ .x6 (by simp), hs1_6], hw0,
        (hs2_keep 8#64 (by decide) (by decide)).trans hs1_m.1,
        (hs2_keep 16#64 (by decide) (by decide)).trans hs1_m.2.1,
        (hs2_keep 24#64 (by decide) (by decide)).trans hs1_m.2.2.1,
        hw4, hw5,
        (hs2_keep 48#64 (by decide) (by decide)).trans hs1_m.2.2.2.1,
        (hs2_keep 56#64 (by decide) (by decide)).trans hs1_m.2.2.2.2,
        ((hr0.trans (c := [.x5, .x6, .x7]) hrC (fun _ h => h) (by simp)).trans
          hrZ (by decide) (by simp)),
        (hm0.trans (memEq_all hmC)).trans hmZ⟩
    | some rs =>
      intro hrn
      rcases hrn with ⟨hrs_len, hs2_reg, hrn_ne, hrn_al, hrn_lo, hrn_hi, hna⟩
      set bf := leaf + 32 * (owner % 4)
      have hbf_lt : bf < 128 := by dsimp only [bf]; omega
      have hs0_18 : s0.getReg .x18 = rNextPtr := by rw [hr0 .x18 (by decide), hs2_reg]
      have hpc1 : s1.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 84) := by
        have hbf : (rNextPtr == 0#64) = false := beq_false_of_ne hrn_ne
        simp only [s1, SymState.toState_pc, bboSymLfChk.res, E.eval, CmpOp.eval, hs0_18, hbf,
          Bool.false_eq_true, ↓reduceIte]; decide
      have hs1_9 : s1.getReg .x9 = BitVec.ofNat 64 (bgsWord1 pos 0 owner) := by
        rw [hrC .x9 (by simp), hr0 .x9 (by decide), hs1]
      have hs1_18 : s1.getReg .x18 = rNextPtr := by rw [hrC .x18 (by simp), hs0_18]
      have hs1_22 : s1.getReg .x22 = BitVec.ofNat 64 leaf := by
        rw [hrC .x22 (by simp), hr0 .x22 (by decide), hs6]
      have hsh48 : (48#64 : Word).toNat % 64 = 48 := rfl
      have hsh5 : (5#64 : Word).toNat % 64 = 5 := rfl
      have hbf_addr : ((BitVec.ofNat 64 leaf + (((BitVec.ofNat 64 (bgsWord1 pos 0 owner) >>> 48) &&& 3#64) <<< 5)) <<< 5) =
          BitVec.ofNat 64 (32 * bf) := bbo_bf_offset pos owner leaf
      have hmem_hi : rNextPtr.toNat + 4096 ≤ MEMORY_BYTES := by simp [MEMORY_BYTES]; omega
      have hoblN : bboSymLfNext.res.obligs s1 := by
        simp only [Result.obligs, bboSymLfNext.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
          hs1_6, hs1_9, hs1_18, hs1_22, hsh48, hsh5, hbf_addr]
        exact ⟨by simp [ADDR_HBUF]; decide,
               by simp [ADDR_HBUF]; decide,
               nodeArray_accessValid hrn_al hmem_hi hbf_lt (off := 16) rfl (by omega),
               nodeArray_accessValid hrn_al hmem_hi hbf_lt (off := 8) rfl (by omega),
               by simpa using nodeArray_accessValid hrn_al hmem_hi hbf_lt (off := 0) rfl (by omega)⟩
      have hstN := symRun_reloc bboSymLfNext bboIndepLfNext (bboSub 84 14 (by omega)) s1 hpc1 hoblN
      set s2 := bboSymLfNext.res.st.toState s1
        (bboSymLfNext.res.pc.eval s1 + (SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 84) - 0x1000#64))
      have hpc2 : s2.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 100) := by
        simp only [s2, SymState.toState_pc, bboSymLfNext.res, E.eval]; decide
      have hrN : RegsPreserved [.x5, .x7, .x28, .x29, .x30] s1 s2 := SymState.regsPreserved bboPresLfNext s1 _
      have hmN : MemEqOutside [(0x1000, 0x1040)] s1 s2 := by
        apply SymState.memEqOutside s1 _
        intro kv hkv a ha
        have h1 := ha (0x1000, 0x1040) (by simp)
        simp only [bboSymLfNext.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
        rcases hkv with rfl | rfl <;>
          (dsimp only [Addr.eval, E.eval]; rw [hs1_6]; intro heq; rw [heq] at h1; simp [ADDR_HBUF] at h1)
      have hna_s1 : s1.getMem (rNextPtr + BitVec.ofNat 64 (32 * bf)) = nodeLo0 (merkleNodeOf (rs.getD bf 0)) ∧
          s1.getMem (rNextPtr + BitVec.ofNat 64 (32 * bf) + 8#64) = nodeLo1 (merkleNodeOf (rs.getD bf 0)) ∧
          s1.getMem (rNextPtr + BitVec.ofNat 64 (32 * bf) + 16#64) =
            BitVec.ofNat 64 (nodeHiBit (merkleNodeOf (rs.getD bf 0))) := by
        have horig := hna bf (by omega)
        have hkeep_na : ∀ off ≤ 16, s1.getMem (rNextPtr + BitVec.ofNat 64 (32 * bf + off)) =
            s.getMem (rNextPtr + BitVec.ofNat 64 (32 * bf + off)) := fun off hoff => by
          rw [hmC, hm0 _ (fun r hr => by
            simp at hr; subst hr; right
            rw [bv_add_small_toNat (by have := rNextPtr.isLt; omega)]; omega)]
        refine ⟨(hkeep_na 0 (by omega)).trans horig.1, ?_, ?_⟩
        · rw [BitVec.add_assoc, show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add]
          exact (hkeep_na 8 (by omega)).trans horig.2.1
        · rw [BitVec.add_assoc, show (16#64 : Word) = BitVec.ofNat 64 16 from rfl, bv_ofNat_add]
          exact (hkeep_na 16 (by omega)).trans horig.2.2
      have hs2_keep : ∀ off : Word, off ≠ 32#64 → off ≠ 40#64 →
          s2.getMem (ADDR_HBUF + off) = s1.getMem (ADDR_HBUF + off) := by
        intro off h32 h40
        rw [SymState.toState_getMem]; dsimp only [bboSymLfNext.res, memEval]
        have hn40 : ADDR_HBUF + off ≠ Addr.eval s1 ⟨some (.reg .x6), 40#64⟩ := by
          dsimp only [Addr.eval, E.eval]; rw [hs1_6]; intro h; exact h40 (by simpa using congrArg (· - ADDR_HBUF) h)
        have hn32 : ADDR_HBUF + off ≠ Addr.eval s1 ⟨some (.reg .x6), 32#64⟩ := by
          dsimp only [Addr.eval, E.eval]; rw [hs1_6]; intro h; exact h32 (by simpa using congrArg (· - ADDR_HBUF) h)
        rw [if_neg hn40, if_neg hn32]
      have hsh41 : (41#64 : Word).toNat % 64 = 41 := rfl
      have hw0 : s2.getReg .x5 = packHdr0 TAG_CIRCUIT KIND_BGS_LEAF layer leaf 0 0
          (hiMaskOf [gEnd, merkleNodeOf (rs.getD bf 0)]) := by
        simp only [s2, SymState.toState_getReg, bboSymLfNext.res, RegFile.get, E.eval, BinOp.eval,
          hs1_5, hs1_9, hs1_18, hs1_22, hsh48, hsh5, hbf_addr, hsh41, hna_s1.2.2]
        exact packHdr0_bgsLeaf_some layer leaf gEnd (merkleNodeOf (rs.getD bf 0)) hl (by omega)
      have hw4 : s2.getMem (ADDR_HBUF + 32#64) = nodesPayloadWord [gEnd, merkleNodeOf (rs.getD bf 0)] 2 := by
        rw [SymState.toState_getMem]; dsimp only [bboSymLfNext.res, memEval]
        have hn40 : ADDR_HBUF + 32#64 ≠ Addr.eval s1 ⟨some (.reg .x6), 40#64⟩ := by
          dsimp only [Addr.eval, E.eval]; rw [hs1_6]; decide
        rw [if_neg hn40, if_pos (by dsimp only [Addr.eval, E.eval]; rw [hs1_6])]
        simp only [E.eval, BinOp.eval, hs1_9, hs1_18, hs1_22, hsh48, hsh5, hbf_addr, hna_s1.1, nodesPayloadWord]
        rfl
      have hw5 : s2.getMem (ADDR_HBUF + 40#64) = nodesPayloadWord [gEnd, merkleNodeOf (rs.getD bf 0)] 3 := by
        rw [SymState.toState_getMem]; dsimp only [bboSymLfNext.res, memEval]
        rw [if_pos (by dsimp only [Addr.eval, E.eval]; rw [hs1_6])]
        simp only [E.eval, BinOp.eval, hs1_9, hs1_18, hs1_22, hsh48, hsh5, hbf_addr, hna_s1.2.1, nodesPayloadWord]
        rfl
      refine ⟨13 + 1 + 14, s2, by omega,
        Steps.of_eq ((hst0.trans hstC).trans hstN)
          (by have h0 : bboSymLfPre.res.steps = 13 := rfl; have h1 : bboSymLfChk.res.steps = 1 := rfl
              have h2 : bboSymLfNext.res.steps = 14 := rfl; omega)
          (by have h0 : bboSymLfPre.res.cycles = 13 := rfl; have h1 : bboSymLfChk.res.cycles = 1 := rfl
              have h2 : bboSymLfNext.res.cycles = 14 := rfl; omega),
        hpc2, by rw [hrN .x6 (by decide), hs1_6], hw0,
        (hs2_keep 8#64 (by decide) (by decide)).trans hs1_m.1,
        (hs2_keep 16#64 (by decide) (by decide)).trans hs1_m.2.1,
        (hs2_keep 24#64 (by decide) (by decide)).trans hs1_m.2.2.1,
        hw4, hw5,
        (hs2_keep 48#64 (by decide) (by decide)).trans hs1_m.2.2.2.1,
        (hs2_keep 56#64 (by decide) (by decide)).trans hs1_m.2.2.2.2,
        ((hr0.trans (c := [.x5, .x6, .x7]) hrC (fun _ h => h) (by simp)).trans
          hrN (by decide) (by decide)),
        (hm0.trans (memEq_all hmC)).trans hmN⟩
  obtain ⟨kMid, s2, hkMid_le, hstMid, hpc2, hs2_6, hw0, hw1, hw2, hw3, hw4, hw5, hw6, hw7, hrMid, hmMid⟩ := hmid
  -- 3. bboBlkLfHash (idx 100..106): store w0 and hash arguments
  have hoblH : bboSymLfHash.res.obligs s2 := by
    simp only [Result.obligs, bboSymLfHash.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs2_6, ADDR_HBUF]; decide
  have hstH := symRun_reloc bboSymLfHash bboIndepLfHash (bboSub 100 6 (by omega)) s2 hpc2 hoblH
  set t := bboSymLfHash.res.st.toState s2
    (bboSymLfHash.res.pc.eval s2 + (SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 100) - 0x1000#64))
  have hpcT : t.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 106) := by
    simp only [t, SymState.toState_pc, bboSymLfHash.res, E.eval]; decide
  have ht5 : t.getReg .x5 = 0#64 := by simp only [t, SymState.toState_getReg, bboSymLfHash.res, RegFile.get, E.eval]
  have ht10 : t.getReg .x10 = ADDR_HBUF := by
    simp only [t, SymState.toState_getReg, bboSymLfHash.res, RegFile.get, E.eval, ADDR_HBUF]
  have ht11 : t.getReg .x11 = 64#64 := by simp only [t, SymState.toState_getReg, bboSymLfHash.res, RegFile.get, E.eval]
  have ht12 : t.getReg .x12 = ADDR_HOUT := by
    simp only [t, SymState.toState_getReg, bboSymLfHash.res, RegFile.get, E.eval, ADDR_HOUT]
  have hval : hashArgumentsValid t = true :=
    hashArgumentsValid_of t ADDR_HBUF ADDR_HOUT 1 ht10 ht11 ht12 le_rfl
      (by decide) (by decide) (by decide) (by decide)
  have hrH : RegsPreserved [.x5, .x10, .x11, .x12] s2 t := SymState.regsPreserved bboPresLfHash s2 _
  have hmH : MemEqOutside [(0x1000, 0x1040)] s2 t := by
    apply SymState.memEqOutside s2 _
    intro kv hkv a ha
    have h1 := ha (0x1000, 0x1040) (by simp)
    simp only [bboSymLfHash.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    subst hkv; dsimp only [Addr.eval, E.eval]; rw [hs2_6]; intro heq; rw [heq] at h1; simp [ADDR_HBUF] at h1
  have ht_keep : ∀ off : Word, off ≠ 0#64 → t.getMem (ADDR_HBUF + off) = s2.getMem (ADDR_HBUF + off) := by
    intro off hoff
    rw [SymState.toState_getMem]; dsimp only [bboSymLfHash.res, memEval]
    have hne : ADDR_HBUF + off ≠ Addr.eval s2 ⟨some (.reg .x6), 0#64⟩ := by
      dsimp only [Addr.eval, E.eval]; rw [hs2_6, BitVec.add_zero]
      intro h; exact hoff (by simpa using congrArg (· - ADDR_HBUF) h)
    rw [if_neg hne]
  have hq : hashInput t = wireBgsLeaf pos 0 layer owner leaf gEnd
      (rNext.map fun rs => merkleNodeOf (rs.getD (leaf + 32 * (owner % 4)) 0)) := by
    rw [hashInput_eq_mkQuery t ADDR_HBUF 1 le_rfl ht10 ht11 (by decide) (by decide)]
    unfold wireBgsLeaf wireCircuit
    apply mkQuery_congr; intro j hj
    have hcases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [Nat.mul_zero, BitVec.ofNat_eq_ofNat, BitVec.add_zero, ↓reduceIte]
      rw [SymState.toState_getMem]; dsimp only [bboSymLfHash.res, memEval]
      rw [if_pos (by dsimp only [Addr.eval, E.eval]; rw [hs2_6, BitVec.add_zero])]
      exact hw0
    · simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceIte]; exact (ht_keep 8#64 (by decide)).trans hw1
    · simp only [show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide, ↓reduceIte]
      refine (ht_keep 16#64 (by decide)).trans (hw2.trans ?_)
      cases rNext <;> simp [nodesPayloadWord]
    · simp only [show (3 : Nat) ≠ 0 by decide, show (3 : Nat) ≠ 1 by decide, ↓reduceIte]
      refine (ht_keep 24#64 (by decide)).trans (hw3.trans ?_)
      cases rNext <;> simp [nodesPayloadWord]
    · simp only [show (4 : Nat) ≠ 0 by decide, show (4 : Nat) ≠ 1 by decide, ↓reduceIte]
      exact (ht_keep 32#64 (by decide)).trans hw4
    · simp only [show (5 : Nat) ≠ 0 by decide, show (5 : Nat) ≠ 1 by decide, ↓reduceIte]
      exact (ht_keep 40#64 (by decide)).trans hw5
    · simp only [show (6 : Nat) ≠ 0 by decide, show (6 : Nat) ≠ 1 by decide, ↓reduceIte]
      refine (ht_keep 48#64 (by decide)).trans (hw6.trans ?_)
      cases rNext <;> simp [nodesPayloadWord]
    · simp only [show (7 : Nat) ≠ 0 by decide, show (7 : Nat) ≠ 1 by decide, ↓reduceIte]
      refine (ht_keep 56#64 (by decide)).trans (hw7.trans ?_)
      cases rNext <;> simp [nodesPayloadWord]
  refine ⟨kMid + 6, t, by omega,
    Steps.of_eq (hstMid.trans hstH)
      (by have h3 : bboSymLfHash.res.steps = 6 := rfl; omega)
      (by have h3 : bboSymLfHash.res.cycles = 6 := rfl; omega),
    hpcT, ht5, ht10, ht11, ht12, hval, hq,
    hrMid.trans hrH (by decide) (by decide),
    hmMid.trans hmH⟩

/-- The leaf tail after the guard: `wireBgsLeaf` combine on all 9 layers (`none` on layer 8, `some` on `0..7`). -/
private def leafTail (pos layer owner leaf : Nat) (rNext : Option (List (BitVec 256)))
    (gpair : Node × Option Node) : OracleComp HashSpec (Node × Option Node) := do
  let ans ← hQuery (wireBgsLeaf pos 0 layer owner leaf gpair.1
    (rNext.map fun rs => merkleNodeOf (rs.getD (leaf + 32 * (owner % 4)) 0)))
  pure (chainNodeOf ans, gpair.2)

/-- Non-dependent unfolding of `bgsLeafOneM` (cheap: per-constructor `rfl`). -/
private theorem bgsLeafOneM_eq (pos layer owner leaf : Nat) (rNext : Option (List (BitVec 256)))
    (targetLeaf : Option Nat) (cw : Option BgsDigits) (sd : Node) :
    bgsLeafOneM pos layer owner leaf rNext targetLeaf cw sd = (do
      let gpair ← bgsGuardWithSave pos layer owner BGS_L leaf (bgsCap BGS_L) (leafSaveE leaf targetLeaf cw) sd
      leafTail pos layer owner leaf rNext gpair) := by
  cases targetLeaf with
  | none => rfl
  | some tl =>
    cases cw with
    | none => rfl
    | some d => rfl

/-- Exact lockstep simulation of one BGS owner leaf (`idx 50..111`) against `Scheme.bgsLeafOneM`. -/
theorem bboLeafOne_spec
    (pos layer owner leaf : Nat)
    (rNext : Option (List (BitVec 256))) (rNextPtr : Word)
    (targetLeaf : Option Nat) (cw : Option BgsDigits) (sd : Node) (sp1 : Word)
    (hl : layer < 9) (hlf : leaf < 32) (hsd_hi : nodeHi sd = false)
    (hsp_al : sp1.toNat % 8 = 0) (hsp_lo : 0x8030 ≤ sp1.toNat) (hsp_hi : sp1.toNat ≤ MEMORY_BYTES)
    (s : MachineState)
    (hpc : s.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 50))
    (hsp : s.getReg .x2 = sp1)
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
    SimRun signImage s (bgsLeafOneM pos layer owner leaf rNext targetLeaf cw sd) 344
      (fun t res cost =>
        t.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 111) ∧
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
        cost.steps ≤ 344 ∧
        cost.cycles ≤ 1533 ∧
        cost.blocks = 8 + leafHashBlocks rNext ∧
        cost.calls = 8 + leafHashBlocks rNext) := by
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
      t.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 111) ∧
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
      c2.cycles ≤ 187 ∧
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
          | some rs =>
              rs.length = 128 ∧ u1.getReg .x18 = rNextPtr ∧ rNextPtr ≠ 0#64 ∧
              rNextPtr.toNat % 8 = 0 ∧ 0x6000 ≤ rNextPtr.toNat ∧ rNextPtr.toNat + 4096 ≤ 0x8000 ∧
              RootArrayAt u1 rNextPtr rs := by
        revert hrn
        cases rNext with
        | none => intro hrn; rw [hregs_s_u1 .x18 (by decide)]; exact hrn
        | some rs =>
          intro hrn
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
      obtain ⟨kP, u2, hkP_le, hstP, hu2_pc, hu2_5, hu2_10, hu2_11, hu2_12, hval, hq, hregsP, hmemP⟩ :=
        bboLeafPack_spec pos layer owner leaf gpair.1 rNext rNextPtr (by omega) hlf u1 hu1_pc'
          (by rw [hregs_s_u1 .x8 (by decide), hs0])
          (by rw [hregs_s_u1 .x9 (by decide), hs1])
          hu1_22 hu1_14 hu1_15 hu1_16 hu1_rn
      have hfEc : fetch signImage u2 = some (.base .ECALL) := by
        rw [CodeAt.fetch_at codeAt_bgsBuildOwner_sign 106 0x00000073#32 bboEcallLeaf u2 hu2_pc, decode_ecall]
      have hHash := SimRun.steps_then hstP (SimRun.of_hash hfEc hu2_5 hval hq)
      have hPost := SimRun.then_exists
        (Q := fun w ans _ t =>
          t.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 111) ∧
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
          have hpcW : (writeHash u2 ans).pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 107) := by
            rw [writeHash_pc, hu2_pc]; decide
          have hww := writeHash_getMem_words u2 ans
          rw [hu2_12] at hww
          exact bboLfRed_spec ans leaf (writeHash u2 ans) hpcW
            (by rw [writeHash_regsPreserved [] u2 ans .x22 (by simp), hregsP .x22 (by decide), hu1_22])
            hww.1 hww.2.1 hww.2.2.1)
      have hlt_eq : leafTail pos layer owner leaf rNext gpair =
          (fun ans => (chainNodeOf ans, gpair.2)) <$>
            hQuery (wireBgsLeaf pos 0 layer owner leaf gpair.1
              (rNext.map fun rs => merkleNodeOf (rs.getD (leaf + 32 * (owner % 4)) 0))) := by
        unfold leafTail; rw [map_eq_bind_pure_comp]; rfl
      rw [hlt_eq]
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
        by simp [ExecCost.add, leafHashBlocks]⟩)).conseq (m₂ := 344) (by simp [bgsCap, BGS_L]; omega) ?_
  rintro t res cost ⟨u1, gpair, c1, c2, ⟨cEG, ⟨_, _, _, _, _, _, hcEG_st, hcEG_cy, hcEG_bl, hcEG_ca⟩, _, rfl⟩, _,
    ⟨htpc, ht14, ht15, ht16, ht24, ht25, _, hregs, hmem, hc2_st, hc2_cy, hc2_bl, hc2_ca⟩, _, rfl⟩ _
  refine ⟨htpc, ht14, ht15, ht16, ht24, ht25, hregs, hmem, ?_, ?_, ?_, ?_⟩
  · simp only [ExecCost.add]; simp only [bgsCap, BGS_L] at hcEG_st; omega
  · simp only [ExecCost.add]; simp only [bgsCap, BGS_L] at hcEG_cy; omega
  · simp only [ExecCost.add, hcEG_bl, hc2_bl, bgsCap, BGS_L] <;> omega
  · simp only [ExecCost.add, hcEG_ca, hc2_ca, bgsCap, BGS_L] <;> omega

end ShrincsGolfCandidate.Bgs4.Machine.BgsOwnerHelpers
