import ShrincsGolfCandidate.Bgs4.Machine.BgsOwnerBase
import ShrincsGolfCandidate.Bgs4.Machine.WidthMirrorInstances
import ShrincsGolfCandidate.Bgs4.Machine.WidthLiftGate
import ShrincsGolfCandidate.Bgs4.Machine.WidthLiftExists
namespace ShrincsGolfCandidate.Bgs4.Machine.WidthOwnerBase
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec Rv Base Images BgsTree Codebook Wire Scheme BgsOwnerBase
set_option maxRecDepth 9000
set_option maxHeartbeats 700000
variable [g1b68 : WidthLift.Gate WidthHooks.signMirror 0x1b68#64]
include g1b68
private theorem ownerAt : CodeAt WidthHooks.signMirror SG_PC_bgs_build_owner bboCodeLit := CodeAt.of_take (by decide) (by decide) (by decide) rfl
theorem bboCallBegLeaf : ∀ s, s.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 69) →
    Steps WidthHooks.signMirror s 1 1 ((s.setReg .x1 (SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 70))).setPC SG_PC_bgs_edge_guard) :=
  Steps.of_jal_ra_code ownerAt 69 0xe7dff0ef#32 _ rfl rfl _ _ rfl (by decide)

theorem bboCallBegLeft : ∀ s, s.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 150) →
    Steps WidthHooks.signMirror s 1 1 ((s.setReg .x1 (SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 151))).setPC SG_PC_bgs_edge_guard) :=
  Steps.of_jal_ra_code ownerAt 150 0xd39ff0ef#32 _ rfl rfl _ _ rfl (by decide)

theorem bboCallBegRight : ∀ s, s.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 180) →
    Steps WidthHooks.signMirror s 1 1 ((s.setReg .x1 (SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 181))).setPC SG_PC_bgs_edge_guard) :=
  Steps.of_jal_ra_code ownerAt 180 0xcc1ff0ef#32 _ rfl rfl _ _ rfl (by decide)

theorem bboLbuAt (idx : Nat) (w : BitVec 32) (rd rs1 : Reg) (off : BitVec 12)
    (hw : bboCodeLit[idx]? = some w)
    (hdec : decodeInstruction w = some (.base (.LBU rd rs1 off)))
    (s : MachineState) (hpc : s.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * idx))
    (hv : accessValid (s.getReg rs1 + signExtend12 off) 1 = true) :
    Steps WidthHooks.signMirror s 1 1
      ((s.setReg rd ((s.getByte (s.getReg rs1 + signExtend12 off)).zeroExtend 64)).setPC
        (SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * (idx + 1)))) := by
  have hf : fetch WidthHooks.signMirror s = some (.base (.LBU rd rs1 off)) := by
    rw [CodeAt.fetch_at ownerAt idx w hw s hpc, hdec]
  have hst := Steps.of_lbu hf hv
  have hpc' : s.pc + 4#64 = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * (idx + 1)) := by
    rw [hpc, BitVec.add_assoc, show BitVec.ofNat 64 (4 * idx) + 4#64 = BitVec.ofNat 64 (4 * (idx + 1)) by
      rw [show (4#64 : Word) = BitVec.ofNat 64 4 by rfl, bv_ofNat_add]; congr 1]
  rwa [hpc'] at hst

/-! ============================================================================
    SECTION 3: Prologue, Epilogue, Push, Even PRF, and Odd Seed Specs
    ============================================================================ -/

theorem bboPrologue_spec (s : MachineState)
    (hpc : s.pc = SG_PC_bgs_build_owner)
    (hsp_al : (s.getReg .x2).toNat % 8 = 0)
    (hsp_lo : 0x3080 ≤ (s.getReg .x2).toNat)
    (hsp_hi : (s.getReg .x2).toNat ≤ MEMORY_BYTES) :
    ∃ t : MachineState,
      Steps WidthHooks.signMirror s 10 10 t ∧
      t.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 10) ∧
      t.getReg .x2 = s.getReg .x2 + 0xffffffffffffffb0#64 ∧
      t.getReg .x22 = 0#64 ∧
      t.getReg .x23 = 64#64 ∧
      t.getMem (s.getReg .x2 + 0xffffffffffffffb0#64) = s.getReg .x1 ∧
      t.getMem (s.getReg .x2 + 0xffffffffffffffb0#64 + 8#64) = s.getReg .x22 ∧
      t.getMem (s.getReg .x2 + 0xffffffffffffffb0#64 + 16#64) = s.getReg .x23 ∧
      t.getMem (s.getReg .x2 + 0xffffffffffffffb0#64 + 24#64) = s.getReg .x24 ∧
      t.getMem (s.getReg .x2 + 0xffffffffffffffb0#64 + 32#64) = s.getReg .x25 ∧
      t.getMem (s.getReg .x2 + 0xffffffffffffffb0#64 + 40#64) = s.getReg .x26 ∧
      t.getMem (s.getReg .x2 + 0xffffffffffffffb0#64 + 48#64) = s.getReg .x27 ∧
      RegsPreserved [.x2, .x22, .x23] s t ∧
      MemEqOutside [((s.getReg .x2).toNat - 80, (s.getReg .x2).toNat)] s t := by
  set sp0 := s.getReg .x2
  set sp1 := sp0 + 0xffffffffffffffb0#64
  have hsp1_nat : sp1.toNat = sp0.toNat - 80 := bv_add_neg80_toNat (by omega)
  have hmem := mem_bytes_val
  have hsub : CodeAt WidthHooks.signMirror SG_PC_bgs_build_owner bboBlkPrologue := by
    simpa [bboBlkPrologue] using CodeAt.sub ownerAt 0 10 (by rw [bboCode_len]; omega)
  have hobl : bboSymPrologue.res.obligs s := by
    dsimp only [Result.obligs, bboSymPrologue.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact stack80_rel_accessValid hsp_al (by omega) hsp_hi (off := 48) rfl (by omega)
    · exact stack80_rel_accessValid hsp_al (by omega) hsp_hi (off := 40) rfl (by omega)
    · exact stack80_rel_accessValid hsp_al (by omega) hsp_hi (off := 32) rfl (by omega)
    · exact stack80_rel_accessValid hsp_al (by omega) hsp_hi (off := 24) rfl (by omega)
    · exact stack80_rel_accessValid hsp_al (by omega) hsp_hi (off := 16) rfl (by omega)
    · exact stack80_rel_accessValid hsp_al (by omega) hsp_hi (off := 8)  rfl (by omega)
    · exact stack80_rel_accessValid hsp_al (by omega) hsp_hi (off := 0)  rfl (by omega)
  have hst := symRun_reloc bboSymPrologue bboIndepPrologue hsub s hpc hobl
  set t := bboSymPrologue.res.st.toState s
    (bboSymPrologue.res.pc.eval s + (SG_PC_bgs_build_owner - 0x1000#64))
  have hadd_ne : ∀ c1 c2 : Word, c1 ≠ c2 → sp0 + c1 ≠ sp0 + c2 := by
    intro c1 c2 hne heq
    have h := congrArg (fun x => x - sp0) heq
    rw [BitVec.add_comm sp0 c1, BitVec.add_comm sp0 c2, BitVec.add_sub_cancel, BitVec.add_sub_cancel] at h
    exact hne h
  have hslot_eq : ∀ off : Nat, sp0 + 0xffffffffffffffb0#64 + BitVec.ofNat 64 off =
      sp0 + (0xffffffffffffffb0#64 + BitVec.ofNat 64 off) := fun _ => BitVec.add_assoc _ _ _
  refine ⟨t, hst, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    SymState.regsPreserved bboPresPrologue s _, ?_⟩
  · dsimp only [t]; rw [SymState.toState_pc]; dsimp only [bboSymPrologue.res, E.eval]; decide
  · dsimp only [t]; rw [SymState.toState_getReg]; dsimp only [bboSymPrologue.res, RegFile.get, E.eval, BinOp.eval]
  · dsimp only [t]; rw [SymState.toState_getReg]; dsimp only [bboSymPrologue.res, RegFile.get, E.eval]
  · dsimp only [t]; rw [SymState.toState_getReg]; dsimp only [bboSymPrologue.res, RegFile.get, E.eval]
  · dsimp only [t]; rw [SymState.toState_getMem]; dsimp only [bboSymPrologue.res, memEval]
    rw [if_neg (by change sp0 + 0xffffffffffffffb0#64 ≠ sp0 + 0xffffffffffffffe0#64; exact hadd_ne _ _ (by decide)),
        if_neg (by change sp0 + 0xffffffffffffffb0#64 ≠ sp0 + 0xffffffffffffffd8#64; exact hadd_ne _ _ (by decide)),
        if_neg (by change sp0 + 0xffffffffffffffb0#64 ≠ sp0 + 0xffffffffffffffd0#64; exact hadd_ne _ _ (by decide)),
        if_neg (by change sp0 + 0xffffffffffffffb0#64 ≠ sp0 + 0xffffffffffffffc8#64; exact hadd_ne _ _ (by decide)),
        if_neg (by change sp0 + 0xffffffffffffffb0#64 ≠ sp0 + 0xffffffffffffffc0#64; exact hadd_ne _ _ (by decide)),
        if_neg (by change sp0 + 0xffffffffffffffb0#64 ≠ sp0 + 0xffffffffffffffb8#64; exact hadd_ne _ _ (by decide)),
        if_pos (by change sp0 + 0xffffffffffffffb0#64 = sp0 + 0xffffffffffffffb0#64; rfl)]; rfl
  · dsimp only [t]; rw [hslot_eq 8, SymState.toState_getMem]; dsimp only [bboSymPrologue.res, memEval]
    rw [if_neg (by change sp0 + (0xffffffffffffffb0#64 + 8#64) ≠ sp0 + 0xffffffffffffffe0#64; exact hadd_ne _ _ (by decide)),
        if_neg (by change sp0 + (0xffffffffffffffb0#64 + 8#64) ≠ sp0 + 0xffffffffffffffd8#64; exact hadd_ne _ _ (by decide)),
        if_neg (by change sp0 + (0xffffffffffffffb0#64 + 8#64) ≠ sp0 + 0xffffffffffffffd0#64; exact hadd_ne _ _ (by decide)),
        if_neg (by change sp0 + (0xffffffffffffffb0#64 + 8#64) ≠ sp0 + 0xffffffffffffffc8#64; exact hadd_ne _ _ (by decide)),
        if_neg (by change sp0 + (0xffffffffffffffb0#64 + 8#64) ≠ sp0 + 0xffffffffffffffc0#64; exact hadd_ne _ _ (by decide)),
        if_pos (by change sp0 + (0xffffffffffffffb0#64 + 8#64) = sp0 + 0xffffffffffffffb8#64; rfl)]; rfl
  · dsimp only [t]; rw [hslot_eq 16, SymState.toState_getMem]; dsimp only [bboSymPrologue.res, memEval]
    rw [if_neg (by change sp0 + (0xffffffffffffffb0#64 + 16#64) ≠ sp0 + 0xffffffffffffffe0#64; exact hadd_ne _ _ (by decide)),
        if_neg (by change sp0 + (0xffffffffffffffb0#64 + 16#64) ≠ sp0 + 0xffffffffffffffd8#64; exact hadd_ne _ _ (by decide)),
        if_neg (by change sp0 + (0xffffffffffffffb0#64 + 16#64) ≠ sp0 + 0xffffffffffffffd0#64; exact hadd_ne _ _ (by decide)),
        if_neg (by change sp0 + (0xffffffffffffffb0#64 + 16#64) ≠ sp0 + 0xffffffffffffffc8#64; exact hadd_ne _ _ (by decide)),
        if_pos (by change sp0 + (0xffffffffffffffb0#64 + 16#64) = sp0 + 0xffffffffffffffc0#64; rfl)]; rfl
  · dsimp only [t]; rw [hslot_eq 24, SymState.toState_getMem]; dsimp only [bboSymPrologue.res, memEval]
    rw [if_neg (by change sp0 + (0xffffffffffffffb0#64 + 24#64) ≠ sp0 + 0xffffffffffffffe0#64; exact hadd_ne _ _ (by decide)),
        if_neg (by change sp0 + (0xffffffffffffffb0#64 + 24#64) ≠ sp0 + 0xffffffffffffffd8#64; exact hadd_ne _ _ (by decide)),
        if_neg (by change sp0 + (0xffffffffffffffb0#64 + 24#64) ≠ sp0 + 0xffffffffffffffd0#64; exact hadd_ne _ _ (by decide)),
        if_pos (by change sp0 + (0xffffffffffffffb0#64 + 24#64) = sp0 + 0xffffffffffffffc8#64; rfl)]; rfl
  · dsimp only [t]; rw [hslot_eq 32, SymState.toState_getMem]; dsimp only [bboSymPrologue.res, memEval]
    rw [if_neg (by change sp0 + (0xffffffffffffffb0#64 + 32#64) ≠ sp0 + 0xffffffffffffffe0#64; exact hadd_ne _ _ (by decide)),
        if_neg (by change sp0 + (0xffffffffffffffb0#64 + 32#64) ≠ sp0 + 0xffffffffffffffd8#64; exact hadd_ne _ _ (by decide)),
        if_pos (by change sp0 + (0xffffffffffffffb0#64 + 32#64) = sp0 + 0xffffffffffffffd0#64; rfl)]; rfl
  · dsimp only [t]; rw [hslot_eq 40, SymState.toState_getMem]; dsimp only [bboSymPrologue.res, memEval]
    rw [if_neg (by change sp0 + (0xffffffffffffffb0#64 + 40#64) ≠ sp0 + 0xffffffffffffffe0#64; exact hadd_ne _ _ (by decide)),
        if_pos (by change sp0 + (0xffffffffffffffb0#64 + 40#64) = sp0 + 0xffffffffffffffd8#64; rfl)]; rfl
  · dsimp only [t]; rw [hslot_eq 48, SymState.toState_getMem]; dsimp only [bboSymPrologue.res, memEval]
    rw [if_pos (by change sp0 + (0xffffffffffffffb0#64 + 48#64) = sp0 + 0xffffffffffffffe0#64; rfl)]; rfl
  · intro a ha
    have hout := ha (sp0.toNat - 80, sp0.toNat) (by simp)
    have hne_a : ∀ off : Nat, off ≤ 48 → a ≠ sp0 + (0xffffffffffffffb0#64 + BitVec.ofNat 64 off) := by
      intro off hoff heq
      rw [← BitVec.add_assoc] at heq
      have h := congrArg BitVec.toNat heq
      change a.toNat = (sp1 + BitVec.ofNat 64 off).toNat at h
      rw [bv_add_small_toNat (by omega)] at h; omega
    dsimp only [t]; rw [SymState.toState_getMem]; dsimp only [bboSymPrologue.res, memEval]
    rw [if_neg (by change a ≠ sp0 + (0xffffffffffffffb0#64 + BitVec.ofNat 64 48); exact hne_a 48 (by omega)),
        if_neg (by change a ≠ sp0 + (0xffffffffffffffb0#64 + BitVec.ofNat 64 40); exact hne_a 40 (by omega)),
        if_neg (by change a ≠ sp0 + (0xffffffffffffffb0#64 + BitVec.ofNat 64 32); exact hne_a 32 (by omega)),
        if_neg (by change a ≠ sp0 + (0xffffffffffffffb0#64 + BitVec.ofNat 64 24); exact hne_a 24 (by omega)),
        if_neg (by change a ≠ sp0 + (0xffffffffffffffb0#64 + BitVec.ofNat 64 16); exact hne_a 16 (by omega)),
        if_neg (by change a ≠ sp0 + (0xffffffffffffffb0#64 + BitVec.ofNat 64 8);  exact hne_a 8  (by omega)),
        if_neg (by change a ≠ sp0 + (0xffffffffffffffb0#64 + BitVec.ofNat 64 0);  exact hne_a 0  (by omega))]

theorem bboEpi_spec (sp0 : Word)
    (hsp_al : sp0.toNat % 8 = 0) (hsp_lo : 0x3080 ≤ sp0.toNat) (hsp_hi : sp0.toNat ≤ MEMORY_BYTES)
    (s : MachineState) (hpc : s.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 232))
    (hsp : s.getReg .x2 = sp0 + 0xffffffffffffffb0#64) :
    ∃ t : MachineState,
      Steps WidthHooks.signMirror s 9 9 t ∧
      t.pc = s.getMem (sp0 + 0xffffffffffffffb0#64) &&& ~~~1#64 ∧
      t.getReg .x1 = s.getMem (sp0 + 0xffffffffffffffb0#64) ∧
      t.getReg .x2 = sp0 ∧
      t.getReg .x22 = s.getMem (sp0 + 0xffffffffffffffb0#64 + 8#64) ∧
      t.getReg .x23 = s.getMem (sp0 + 0xffffffffffffffb0#64 + 16#64) ∧
      t.getReg .x24 = s.getMem (sp0 + 0xffffffffffffffb0#64 + 24#64) ∧
      t.getReg .x25 = s.getMem (sp0 + 0xffffffffffffffb0#64 + 32#64) ∧
      t.getReg .x26 = s.getMem (sp0 + 0xffffffffffffffb0#64 + 40#64) ∧
      t.getReg .x27 = s.getMem (sp0 + 0xffffffffffffffb0#64 + 48#64) ∧
      RegsPreserved [.x1, .x2, .x22, .x23, .x24, .x25, .x26, .x27] s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  set sp1 := sp0 + 0xffffffffffffffb0#64
  have hsp1_nat : sp1.toNat = sp0.toNat - 80 := bv_add_neg80_toNat (by omega)
  have hsp1_al : sp1.toNat % 8 = 0 := by omega
  have hsp1_hi : sp1.toNat + 80 ≤ MEMORY_BYTES := by omega
  have hsub : CodeAt WidthHooks.signMirror (SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 232)) bboBlkEpi :=
    CodeAt.sub ownerAt 232 8 (by rw [bboCode_len]; omega)
  have hobl : bboSymEpi.res.obligs s := by
    dsimp only [Result.obligs, bboSymEpi.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval]
    rw [hsp]
    refine ⟨stack80_accessValid hsp1_al hsp1_hi (off := 48) rfl (by omega),
      stack80_accessValid hsp1_al hsp1_hi (off := 40) rfl (by omega),
      stack80_accessValid hsp1_al hsp1_hi (off := 32) rfl (by omega),
      stack80_accessValid hsp1_al hsp1_hi (off := 24) rfl (by omega),
      stack80_accessValid hsp1_al hsp1_hi (off := 16) rfl (by omega),
      stack80_accessValid hsp1_al hsp1_hi (off := 8)  rfl (by omega),
      by simpa using stack80_accessValid hsp1_al hsp1_hi (off := 0) rfl (by omega)⟩
  have hst0 := symRun_reloc bboSymEpi bboIndepEpi hsub s hpc hobl
  set s1 := bboSymEpi.res.st.toState s
    (bboSymEpi.res.pc.eval s + (SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 232) - 0x1000#64))
  have hpc1 : s1.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 240) := by
    dsimp only [s1]; rw [SymState.toState_pc]; dsimp only [bboSymEpi.res, E.eval]; decide
  have hst1 := Steps.of_ret ownerAt 240 bboRetCode s1 hpc1
  have hr0 : RegsPreserved [.x1, .x2, .x22, .x23, .x24, .x25, .x26, .x27] s s1 :=
    SymState.regsPreserved bboPresEpi s _
  have hm0 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil bboMemNilEpi s _
  have hs1_1 : s1.getReg .x1 = s.getMem sp1 := by
    dsimp only [s1]; rw [SymState.toState_getReg]; dsimp only [bboSymEpi.res, RegFile.get, E.eval]; rw [hsp]
  have hs1_2 : s1.getReg .x2 = sp0 := by
    dsimp only [s1]; rw [SymState.toState_getReg]; dsimp only [bboSymEpi.res, RegFile.get, E.eval, BinOp.eval]
    rw [hsp]; exact bv_neg80_add80 sp0
  refine ⟨_, Steps.of_eq (hst0.trans hst1) rfl rfl,
    by change s1.getReg .x1 &&& ~~~1#64 = _; rw [hs1_1],
    by rw [MachineState.getReg_setPC, hs1_1],
    by rw [MachineState.getReg_setPC, hs1_2],
    by rw [MachineState.getReg_setPC]; dsimp only [s1]; rw [SymState.toState_getReg]; dsimp only [bboSymEpi.res, RegFile.get, E.eval, BinOp.eval]; rw [hsp],
    by rw [MachineState.getReg_setPC]; dsimp only [s1]; rw [SymState.toState_getReg]; dsimp only [bboSymEpi.res, RegFile.get, E.eval, BinOp.eval]; rw [hsp],
    by rw [MachineState.getReg_setPC]; dsimp only [s1]; rw [SymState.toState_getReg]; dsimp only [bboSymEpi.res, RegFile.get, E.eval, BinOp.eval]; rw [hsp],
    by rw [MachineState.getReg_setPC]; dsimp only [s1]; rw [SymState.toState_getReg]; dsimp only [bboSymEpi.res, RegFile.get, E.eval, BinOp.eval]; rw [hsp],
    by rw [MachineState.getReg_setPC]; dsimp only [s1]; rw [SymState.toState_getReg]; dsimp only [bboSymEpi.res, RegFile.get, E.eval, BinOp.eval]; rw [hsp],
    by rw [MachineState.getReg_setPC]; dsimp only [s1]; rw [SymState.toState_getReg]; dsimp only [bboSymEpi.res, RegFile.get, E.eval, BinOp.eval]; rw [hsp],
    hr0.trans (setPC_regsPreserved [] s1 _) (fun _ h => h) (by simp),
    fun a => by rw [MachineState.getMem_setPC, hm0 a]⟩

/-- When at `bbo_climb` (`[111]`) with even `s9` (`idx % 2 = 0`), branches to `bbo_push` (`[223]`),
    stores `(a4, a5, a6)` to `TSTACK[s8]`, increments `s6`, and branches to `[10]` if `s6 + 1 < 64`
    or falls through to `[232]` if `s6 + 1 = 64`. -/
theorem bboPush_spec (slot leaf nidx : Nat) (nd : Node)
    (hslot : slot < 8) (hlf : leaf < 64) (hn : nidx < 64) (heven : nidx % 2 = 0)
    (s : MachineState)
    (hpc : s.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 111))
    (hs6 : s.getReg .x22 = BitVec.ofNat 64 leaf)
    (hs7 : s.getReg .x23 = 64#64)
    (hs8 : s.getReg .x24 = BitVec.ofNat 64 slot)
    (hs9 : s.getReg .x25 = BitVec.ofNat 64 nidx)
    (ha4 : s.getReg .x14 = nodeLo0 nd)
    (ha5 : s.getReg .x15 = nodeLo1 nd)
    (ha6 : s.getReg .x16 = BitVec.ofNat 64 (nodeHiBit nd)) :
    ∃ t : MachineState,
      Steps WidthHooks.signMirror s 11 11 t ∧
      t.pc = (if leaf + 1 < 64
              then SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 10)
              else SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 232)) ∧
      t.getReg .x22 = BitVec.ofNat 64 (leaf + 1) ∧
      TStackSlot t slot nd ∧
      RegsPreserved [.x5, .x6, .x22] s t ∧
      MemEqOutside [(0x1600 + 32 * slot, 0x1600 + 32 * slot + 24)] s t := by
  have hsubChk : CodeAt WidthHooks.signMirror (SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 111)) bboBlkClimbChk :=
    CodeAt.sub ownerAt 111 2 (by rw [bboCode_len]; omega)
  have hsubPush : CodeAt WidthHooks.signMirror (SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 223)) bboBlkPush :=
    CodeAt.sub ownerAt 223 9 (by rw [bboCode_len]; omega)
  have hoblChk : bboSymClimbChk.res.obligs s := by
    simp only [Result.obligs, bboSymClimbChk.res, Oblig.all]
  have hst0 := symRun_reloc bboSymClimbChk bboIndepClimbChk hsubChk s hpc hoblChk
  set s1 := bboSymClimbChk.res.st.toState s
    (bboSymClimbChk.res.pc.eval s + (SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 111) - 0x1000#64))
  have hpc1 : s1.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 223) := by
    simp only [s1, SymState.toState_pc, bboSymClimbChk.res, E.eval, CmpOp.eval, BinOp.eval, hs9]
    rw [bv_and1_eq_mod2 (by omega), heven]; decide
  have hr0 : RegsPreserved [.x5] s s1 := SymState.regsPreserved bboPresClimbChk s _
  have hm0 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil bboMemNilClimbChk s _
  have hs1_22 : s1.getReg .x22 = BitVec.ofNat 64 leaf := by rw [hr0 .x22 (by decide), hs6]
  have hs1_23 : s1.getReg .x23 = 64#64 := by rw [hr0 .x23 (by decide), hs7]
  have hs1_24 : s1.getReg .x24 = BitVec.ofNat 64 slot := by rw [hr0 .x24 (by decide), hs8]
  have hs1_14 : s1.getReg .x14 = nodeLo0 nd := by rw [hr0 .x14 (by decide), ha4]
  have hs1_15 : s1.getReg .x15 = nodeLo1 nd := by rw [hr0 .x15 (by decide), ha5]
  have hs1_16 : s1.getReg .x16 = BitVec.ofNat 64 (nodeHiBit nd) := by rw [hr0 .x16 (by decide), ha6]
  have hsh5 : (5#64 : Word).toNat % 64 = 5 := rfl
  have hts_slot_eq : ∀ off : Nat,
      (BitVec.ofNat 64 slot <<< 5) + (ADDR_TSTACK + BitVec.ofNat 64 off) =
      ADDR_TSTACK + BitVec.ofNat 64 (32 * slot + off) := by
    intro off
    rw [bv_ofNat_shl, BitVec.add_comm, BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 off), bv_ofNat_add]
    congr 2; omega
  have hts0 : (BitVec.ofNat 64 slot <<< 5) + 5632#64 = ADDR_TSTACK + BitVec.ofNat 64 (32 * slot) := by
    simpa [ADDR_TSTACK] using hts_slot_eq 0
  have hts8 : (BitVec.ofNat 64 slot <<< 5) + 5640#64 = ADDR_TSTACK + BitVec.ofNat 64 (32 * slot + 8) := by
    simpa [ADDR_TSTACK] using hts_slot_eq 8
  have hts16 : (BitVec.ofNat 64 slot <<< 5) + 5648#64 = ADDR_TSTACK + BitVec.ofNat 64 (32 * slot + 16) := by
    simpa [ADDR_TSTACK] using hts_slot_eq 16
  have hts_toNat : ADDR_TSTACK.toNat = 0x1600 := rfl
  have hoblPush : bboSymPush.res.obligs s1 := by
    simp only [Result.obligs, bboSymPush.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, BinOp.eval,
      hs1_24, hsh5, hts0, hts8, hts16]
    refine ⟨?_, ?_, ?_⟩
    · simpa [BitVec.add_assoc, bv_ofNat_add] using tstack_accessValid hslot (off := 16) rfl (by omega)
    · simpa [BitVec.add_assoc, bv_ofNat_add] using tstack_accessValid hslot (off := 8)  rfl (by omega)
    · simpa [BitVec.add_assoc, bv_ofNat_add] using tstack_accessValid hslot (off := 0)  rfl (by omega)
  have hst1 := symRun_reloc bboSymPush bboIndepPush hsubPush s1 hpc1 hoblPush
  set t := bboSymPush.res.st.toState s1
    (bboSymPush.res.pc.eval s1 + (SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 223) - 0x1000#64))
  have hr1 : RegsPreserved [.x5, .x6, .x22] s1 t := SymState.regsPreserved bboPresPush s1 _
  have hlt_slt : BitVec.slt (BitVec.ofNat 64 leaf + 1#64) 64#64 = decide (leaf + 1 < 64) := by
    rw [show (1#64 : Word) = BitVec.ofNat 64 1 by rfl, show (64#64 : Word) = BitVec.ofNat 64 64 by rfl,
        bv_ofNat_add, bv_ofNat_slt_small (by omega) (by omega)]
  have hne_off : ∀ o1 o2 : Nat, o1 ≤ 16 → o2 ≤ 16 → o1 ≠ o2 →
      ADDR_TSTACK + BitVec.ofNat 64 (32 * slot + o1) ≠ ADDR_TSTACK + BitVec.ofNat 64 (32 * slot + o2) := by
    intro o1 o2 h1 h2 hne heq
    have h := congrArg BitVec.toNat heq
    rw [bv_add_small_toNat (by omega), bv_add_small_toNat (by omega)] at h; omega
  refine ⟨t, Steps.of_eq (hst0.trans hst1) rfl rfl, ?_, ?_, ?_,
    hr0.trans hr1 (by decide) (fun _ h => h), ?_⟩
  · simp only [t, SymState.toState_pc, bboSymPush.res, E.eval, CmpOp.eval, BinOp.eval,
      hs1_22, hs1_23, hlt_slt]
    by_cases hlt : leaf + 1 < 64
    · simp only [hlt, decide_true, ↓reduceIte]; decide
    · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]; decide
  · simp only [t, SymState.toState_getReg, bboSymPush.res, RegFile.get, E.eval, BinOp.eval, hs1_22]
    rw [show (1#64 : Word) = BitVec.ofNat 64 1 by rfl, bv_ofNat_add]
  · refine ⟨?_, ?_, ?_⟩
    · simp only [t, SymState.toState_getMem, bboSymPush.res, memEval, Addr.eval, E.eval, BinOp.eval,
        hs1_24, hs1_14, hsh5, hts0, hts8, hts16]
      rw [if_neg (by simpa using hne_off 0 16 (by omega) (by omega) (by omega)),
          if_neg (by simpa using hne_off 0 8  (by omega) (by omega) (by omega)), if_pos trivial]
    · simp only [t, SymState.toState_getMem, bboSymPush.res, memEval, Addr.eval, E.eval, BinOp.eval,
        hs1_24, hs1_15, hsh5, hts8, hts16]
      rw [if_neg (hne_off 8 16 (by omega) (by omega) (by omega)), if_pos trivial]
    · simp only [t, SymState.toState_getMem, bboSymPush.res, memEval, Addr.eval, E.eval, BinOp.eval,
        hs1_24, hs1_16, hsh5, hts16]
      rw [if_pos trivial]
  · intro a ha
    have hout := ha (0x1600 + 32 * slot, 0x1600 + 32 * slot + 24) (by simp)
    have hne_a : ∀ off : Nat, off ≤ 16 → a ≠ ADDR_TSTACK + BitVec.ofNat 64 (32 * slot + off) := by
      intro off hoff heq
      have h := congrArg BitVec.toNat heq
      rw [bv_add_small_toNat (by omega)] at h; omega
    rw [← hm0 a]
    simp only [t, SymState.toState_getMem, bboSymPush.res, memEval, Addr.eval, E.eval, BinOp.eval,
      hs1_24, hsh5, hts0, hts8, hts16]
    rw [if_neg (hne_a 16 (by omega)), if_neg (hne_a 8 (by omega)), if_neg (by simpa using hne_a 0 (by omega))]

/-- Even leaf (`s6 = 2 * pair`): queries `wireBgsPrf pos 0 layer owner pair skSeed`,
    puts `s0 = seedNode (ans[0..127])` in `(a4, a5)`, stores `s1 = seedNode (ans[128..255])` in `ODD_SEED`,
    and jumps to `bbo_seed_ok` (`[50]`). -/
theorem bboEvenPrf_spec (skSeed : BitVec 128) (pos layer owner pair : Nat)
    (hl : layer < 16) (hp : pair < 32)
    (s : MachineState)
    (hpc : s.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 10))
    (hs0 : s.getReg .x8 = BitVec.ofNat 64 layer)
    (hs1 : s.getReg .x9 = BitVec.ofNat 64 (bgsWord1 pos 0 owner))
    (hs6 : s.getReg .x22 = BitVec.ofNat 64 (2 * pair))
    (hsk : SkSeedAt s skSeed) :
    WidthLift.Run WidthImages.signImage s (hQuery (wireBgsPrf pos 0 layer owner pair skSeed)) 36
      (fun t ans cost =>
        let s0 := seedNode (ans.extractLsb' 0 128)
        let s1 := seedNode (ans.extractLsb' 128 128)
        t.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 50) ∧
        t.getReg .x14 = nodeLo0 s0 ∧
        t.getReg .x15 = nodeLo1 s0 ∧
        t.getMem ADDR_ODD_SEED = nodeLo0 s1 ∧
        t.getMem (ADDR_ODD_SEED + 8#64) = nodeLo1 s1 ∧
        RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x14, .x15, .x28] s t ∧
        MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220), (0x2a00, 0x2a10)] s t ∧
        cost = ⟨36, 165, 1, 1⟩) := by
  have hsubPar : CodeAt WidthHooks.signMirror (SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 10)) bboBlkParity :=
    CodeAt.sub ownerAt 10 2 (by rw [bboCode_len]; omega)
  have hsubA : CodeAt WidthHooks.signMirror (SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 12)) bboBlkPrfA :=
    CodeAt.sub ownerAt 12 13 (by rw [bboCode_len]; omega)
  have hsubB : CodeAt WidthHooks.signMirror (SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 25)) bboBlkPrfB :=
    CodeAt.sub ownerAt 25 9 (by rw [bboCode_len]; omega)
  have hsubPost : CodeAt WidthHooks.signMirror (SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 35)) bboBlkPrfPost :=
    CodeAt.sub ownerAt 35 11 (by rw [bboCode_len]; omega)
  -- 1. [10..11] parity check (even -> fall through to [12])
  have hst0 := symRun_reloc bboSymParity bboIndepParity hsubPar s hpc
    (by simp only [Result.obligs, bboSymParity.res, Oblig.all])
  set s1 := bboSymParity.res.st.toState s
    (bboSymParity.res.pc.eval s + (SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 10) - 0x1000#64))
  have hpc1 : s1.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 12) := by
    simp only [s1, SymState.toState_pc, bboSymParity.res, E.eval, CmpOp.eval, BinOp.eval, hs6]
    rw [bv_and1_eq_mod2 (by omega), show (2 * pair) % 2 = 0 by omega]; decide
  have hr0 : RegsPreserved [.x5] s s1 := SymState.regsPreserved bboPresParity s _
  have hm0 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil bboMemNilParity s _
  have hs1_8  : s1.getReg .x8  = BitVec.ofNat 64 layer := by rw [hr0 .x8 (by decide), hs0]
  have hs1_9  : s1.getReg .x9  = BitVec.ofNat 64 (bgsWord1 pos 0 owner) := by rw [hr0 .x9 (by decide), hs1]
  have hs1_22 : s1.getReg .x22 = BitVec.ofNat 64 (2 * pair) := by rw [hr0 .x22 (by decide), hs6]
  -- 2. [12..24] PrfA: HBUF[0..24]
  have hstA := symRun_reloc bboSymPrfA bboIndepPrfA hsubA s1 hpc1
    (by simp only [Result.obligs, bboSymPrfA.res, Oblig.all])
  set s2 := bboSymPrfA.res.st.toState s1
    (bboSymPrfA.res.pc.eval s1 + (SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 12) - 0x1000#64))
  have hpc2 : s2.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 25) := by
    dsimp only [s2]; rw [SymState.toState_pc]; dsimp only [bboSymPrfA.res, E.eval]; decide
  have hrA : RegsPreserved [.x5, .x6, .x7, .x28] s1 s2 := SymState.regsPreserved bboPresPrfA s1 _
  have hs2_x6 : s2.getReg .x6 = ADDR_HBUF := by
    dsimp only [s2]; rw [SymState.toState_getReg]; dsimp only [bboSymPrfA.res, RegFile.get, E.eval]; rfl
  have h1  : (1#64 : Word).toNat % 64 = 1 := rfl
  have h12 : (12#64 : Word).toNat % 64 = 12 := rfl
  have h16 : (16#64 : Word).toNat % 64 = 16 := rfl
  have hs2_m0 : s2.getMem ADDR_HBUF = packHdr0 TAG_PRF 1 layer pair 0 0 0 := by
    dsimp only [s2]; rw [SymState.toState_getMem]; simp only [bboSymPrfA.res, memEval, Addr.eval, ADDR_HBUF, BitVec.reduceEq, ↓reduceIte]
    dsimp only [E.eval, BinOp.eval]
    rw [hs1_8, hs1_22, h1, h12, h16, bv_ofNat_shr_small (by omega), show (2 * pair) / 2 ^ 1 = pair by omega]
    exact packHdr0_bgsPrf layer pair hl (by omega)
  have hs2_m8 : s2.getMem (ADDR_HBUF + 8#64) = BitVec.ofNat 64 (bgsWord1 pos 0 owner) := by
    dsimp only [s2]; rw [SymState.toState_getMem]; simp only [bboSymPrfA.res, memEval, Addr.eval, ADDR_HBUF, BitVec.reduceAdd, BitVec.reduceEq, ↓reduceIte]
    dsimp only [E.eval]; exact hs1_9
  have hs2_m16 : s2.getMem (ADDR_HBUF + 16#64) = skSeed.extractLsb' 0 64 := by
    dsimp only [s2]; rw [SymState.toState_getMem]; simp only [bboSymPrfA.res, memEval, Addr.eval, ADDR_HBUF, BitVec.reduceAdd, BitVec.reduceEq, ↓reduceIte]
    dsimp only [E.eval]; rw [hm0]; exact hsk.1
  have hs2_m24 : s2.getMem (ADDR_HBUF + 24#64) = skSeed.extractLsb' 64 64 := by
    dsimp only [s2]; rw [SymState.toState_getMem]; simp only [bboSymPrfA.res, memEval, Addr.eval, ADDR_HBUF, BitVec.reduceAdd, ↓reduceIte]
    dsimp only [E.eval]; rw [hm0]; exact hsk.2
  have hmemA : MemEqOutside [(0x1000, 0x1040)] s1 s2 := by
    intro a ha
    have hout := ha (0x1000, 0x1040) (by simp)
    have h0   : a ≠ 0x1000#64 := by intro h; rw [h] at hout; simp at hout
    have h8   : a ≠ 0x1008#64 := by intro h; rw [h] at hout; simp at hout
    have h16' : a ≠ 0x1010#64 := by intro h; rw [h] at hout; simp at hout
    have h24  : a ≠ 0x1018#64 := by intro h; rw [h] at hout; simp at hout
    dsimp only [s2]; rw [SymState.toState_getMem]; simp only [bboSymPrfA.res, memEval, Addr.eval, h24, h16', h8, h0, ↓reduceIte]
  -- 3. [25..33] PrfB: HBUF[32..56] = 0 + ecall args
  have hstB := symRun_reloc bboSymPrfB bboIndepPrfB hsubB s2 hpc2
    (by simp only [Result.obligs, bboSymPrfB.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hs2_x6, ADDR_HBUF]
        decide)
  set s3 := bboSymPrfB.res.st.toState s2
    (bboSymPrfB.res.pc.eval s2 + (SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 25) - 0x1000#64))
  have hpc3 : s3.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 34) := by
    dsimp only [s3]; rw [SymState.toState_pc]; dsimp only [bboSymPrfB.res, E.eval]; decide
  have hrB : RegsPreserved [.x5, .x10, .x11, .x12] s2 s3 := SymState.regsPreserved bboPresPrfB s2 _
  have hs3_x5  : s3.getReg .x5  = 0#64 := by dsimp only [s3]; rw [SymState.toState_getReg]; dsimp only [bboSymPrfB.res, RegFile.get, E.eval]
  have hs3_x10 : s3.getReg .x10 = ADDR_HBUF := by dsimp only [s3]; rw [SymState.toState_getReg]; dsimp only [bboSymPrfB.res, RegFile.get, E.eval]; rfl
  have hs3_x11 : s3.getReg .x11 = BitVec.ofNat 64 64 := by dsimp only [s3]; rw [SymState.toState_getReg]; dsimp only [bboSymPrfB.res, RegFile.get, E.eval]
  have hs3_x12 : s3.getReg .x12 = ADDR_HOUT := by dsimp only [s3]; rw [SymState.toState_getReg]; dsimp only [bboSymPrfB.res, RegFile.get, E.eval]; rfl
  have hmemB : MemEqOutside [(0x1000, 0x1040)] s2 s3 := by
    intro a ha
    have hout := ha (0x1000, 0x1040) (by simp)
    have h32 : a ≠ ADDR_HBUF + 32#64 := by intro h; rw [h] at hout; simp [ADDR_HBUF] at hout
    have h40 : a ≠ ADDR_HBUF + 40#64 := by intro h; rw [h] at hout; simp [ADDR_HBUF] at hout
    have h48 : a ≠ ADDR_HBUF + 48#64 := by intro h; rw [h] at hout; simp [ADDR_HBUF] at hout
    have h56 : a ≠ ADDR_HBUF + 56#64 := by intro h; rw [h] at hout; simp [ADDR_HBUF] at hout
    simp only [s3, SymState.toState_getMem, bboSymPrfB.res, memEval, Addr.eval, E.eval, hs2_x6]
    rw [if_neg h56, if_neg h48, if_neg h40, if_neg h32]
  -- 4. [34] ecall hash (wireBgsPrf)
  have hfEcall : fetch WidthHooks.signMirror s3 = some (.base .ECALL) := by
    rw [CodeAt.fetch_at ownerAt 34 _ bboEcallPrf s3 hpc3, decode_ecall]
  have hvalid : hashArgumentsValid s3 = true :=
    hashArgumentsValid_of s3 ADDR_HBUF ADDR_HOUT 1 hs3_x10 hs3_x11 hs3_x12
      (by decide) (by decide) (by decide) (by decide) (by decide)
  have hquery : hashInput s3 = wireBgsPrf pos 0 layer owner pair skSeed := by
    rw [hashInput_eq_mkQuery s3 ADDR_HBUF 1 (by decide) hs3_x10 hs3_x11 (by decide) (by decide)]
    unfold wireBgsPrf wirePrf
    apply mkQuery_congr; intro w hw
    have hw_cases : w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3 ∨ w = 4 ∨ w = 5 ∨ w = 6 ∨ w = 7 := by omega
    rcases hw_cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [Nat.mul_zero, BitVec.add_zero, ↓reduceIte]
      simp only [s3, SymState.toState_getMem, bboSymPrfB.res, memEval, Addr.eval, E.eval, hs2_x6]
      rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide)]
      exact hs2_m0
    · simp only [Nat.mul_one, show ¬ ((1 : Nat) = 0) by decide, ↓reduceIte]
      simp only [s3, SymState.toState_getMem, bboSymPrfB.res, memEval, Addr.eval, E.eval, hs2_x6]
      rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide)]
      exact hs2_m8
    · simp only [show ¬ ((2 : Nat) = 0) by decide, show ¬ ((2 : Nat) = 1) by decide, ↓reduceIte]
      simp only [s3, SymState.toState_getMem, bboSymPrfB.res, memEval, Addr.eval, E.eval, hs2_x6]
      rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide)]
      exact hs2_m16
    · simp only [show ¬ ((3 : Nat) = 0) by decide, show ¬ ((3 : Nat) = 1) by decide,
        show ¬ ((3 : Nat) = 2) by decide, ↓reduceIte]
      simp only [s3, SymState.toState_getMem, bboSymPrfB.res, memEval, Addr.eval, E.eval, hs2_x6]
      rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_neg (by decide)]
      exact hs2_m24
    · simp only [s3, SymState.toState_getMem, bboSymPrfB.res, memEval, Addr.eval, E.eval, hs2_x6]
      rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), if_pos (by decide)]; rfl
    · simp only [s3, SymState.toState_getMem, bboSymPrfB.res, memEval, Addr.eval, E.eval, hs2_x6]
      rw [if_neg (by decide), if_neg (by decide), if_pos (by decide)]; rfl
    · simp only [s3, SymState.toState_getMem, bboSymPrfB.res, memEval, Addr.eval, E.eval, hs2_x6]
      rw [if_neg (by decide), if_pos (by decide)]; rfl
    · simp only [s3, SymState.toState_getMem, bboSymPrfB.res, memEval, Addr.eval, E.eval, hs2_x6]
      rw [if_pos (by decide)]; rfl
  have hPre := WidthLift.Mirror.steps_then (Steps.of_eq ((hst0.trans hstA).trans hstB) rfl rfl)
    (WidthLift.Gate.exec (old:=WidthHooks.signMirror) (pc:=0x1b68#64) s3 _ hpc3 hs3_x5 hvalid hquery)
  -- 5. [35..45] PrfPost: load HOUT[0..24], store ODD_SEED[0..8], j [50]
  have hPost : ∀ (u : MachineState) (ans : BitVec 256) (c1 : ExecCost),
      (∃ c', (u = writeHash s3 ans ∧
              c' = ⟨1, ORACLE_QUERY_RISCV_CYCLES * (wireBgsPrf pos 0 layer owner pair skSeed).blocks,
                    (wireBgsPrf pos 0 layer owner pair skSeed).blocks, 1⟩) ∧
            c'.steps ≤ 1 ∧ c1 = (ExecCost.mk 24 24 0 0).add c') →
      c1.steps ≤ 24 + 1 →
      Steps WidthHooks.signMirror u 11 11
        (bboSymPrfPost.res.st.toState u
          (bboSymPrfPost.res.pc.eval u + (SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 35) - 0x1000#64))) := by
    intro u ans c1 ⟨c', ⟨hu, _⟩, _, _⟩ _
    have hupc : u.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 35) := by
      rw [hu, writeHash_pc, hpc3, BitVec.add_assoc]; rfl
    exact symRun_reloc bboSymPrfPost bboIndepPrfPost hsubPost u hupc
      (by simp only [Result.obligs, bboSymPrfPost.res, Oblig.all])
  have hAll := WidthLift.Mirror.then_steps hPre hPost
  refine hAll.conseq (m₂ := 36) (by decide) ?_
  rintro t ans cost ⟨u, c1, ⟨c', ⟨hu, rfl⟩, _, rfl⟩, _, rfl, rfl⟩ _
  have hw := writeHash_getMem_words s3 ans
  rw [hs3_x12] at hw
  let pcT := bboSymPrfPost.res.pc.eval u + (SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 35) - 0x1000#64)
  have hrP : RegsPreserved [.x6, .x7, .x14, .x15, .x28] u (bboSymPrfPost.res.st.toState u pcT) :=
    SymState.regsPreserved bboPresPrfPost u pcT
  have hmem_wh : MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220), (0x2a00, 0x2a10)] s3 u := by
    rw [hu]; apply writeHash_memEqOutside
    intro k hk addr haddr heq
    have hout := haddr (0x1200, 0x1220) (by simp)
    rw [heq, hs3_x12] at hout
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl <;> simp [ADDR_HOUT] at hout
  have hmemP : MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220), (0x2a00, 0x2a10)] u
      (bboSymPrfPost.res.st.toState u pcT) := by
    intro a ha
    have hout := ha (0x2a00, 0x2a10) (by simp)
    have h0 : a ≠ 0x2a00#64 := by intro h; rw [h] at hout; simp at hout
    have h8 : a ≠ 0x2a08#64 := by intro h; rw [h] at hout; simp at hout
    rw [SymState.toState_getMem]; simp only [bboSymPrfPost.res, memEval, Addr.eval, h8, h0, ↓reduceIte]
  have hmem_s_s3 : MemEqOutside [(0x1000, 0x1040), (0x1200, 0x1220), (0x2a00, 0x2a10)] s s3 := by
    intro a ha
    have h1000 : ∀ rng ∈ [(0x1000, 0x1040)], a.toNat < rng.1 ∨ rng.2 ≤ a.toNat :=
      fun rng hrng => by simp at hrng; subst hrng; exact ha (0x1000, 0x1040) (by simp)
    rw [hmemB a h1000, hmemA a h1000, hm0 a]
  have hregs_s_s2 : RegsPreserved [.x5, .x6, .x7, .x28] s s2 :=
    hr0.trans hrA (by decide) (fun _ h => h)
  have hregs_s_s3 : RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x14, .x15, .x28] s s3 :=
    hregs_s_s2.trans hrB (by decide) (by decide)
  have hregs_s_u : RegsPreserved [.x5, .x6, .x7, .x10, .x11, .x12, .x14, .x15, .x28] s u :=
    hregs_s_s3.trans (by rw [hu]; exact writeHash_regsPreserved [] s3 ans) (fun _ h => h) (by simp)
  have hbl : (wireBgsPrf pos 0 layer owner pair skSeed).blocks = 1 := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [SymState.toState_pc]; dsimp only [pcT, bboSymPrfPost.res, E.eval]; decide
  · rw [SymState.toState_getReg]; dsimp only [bboSymPrfPost.res, RegFile.get, E.eval]
    rw [hu, show (0x1200#64 : Word) = ADDR_HOUT by rfl, hw.1, nodeLo0_seedNode_lo]
  · rw [SymState.toState_getReg]; dsimp only [bboSymPrfPost.res, RegFile.get, E.eval]
    rw [hu, show (0x1208#64 : Word) = ADDR_HOUT + 8#64 by rfl, hw.2.1, nodeLo1_seedNode_lo]
  · rw [SymState.toState_getMem]; simp only [bboSymPrfPost.res, memEval, Addr.eval, ADDR_ODD_SEED, BitVec.reduceEq, ↓reduceIte]
    dsimp only [E.eval]
    rw [hu, show (0x1210#64 : Word) = ADDR_HOUT + 16#64 by rfl, hw.2.2.1, nodeLo0_seedNode_hi]
  · rw [SymState.toState_getMem]; simp only [bboSymPrfPost.res, memEval, Addr.eval, ADDR_ODD_SEED, BitVec.reduceAdd, ↓reduceIte]
    dsimp only [E.eval]
    rw [hu, show (0x1218#64 : Word) = ADDR_HOUT + 24#64 by rfl, hw.2.2.2, nodeLo1_seedNode_hi]
  · exact hregs_s_u.trans hrP (fun _ h => h) (by decide)
  · exact (hmem_s_s3.trans hmem_wh).trans hmemP
  · simp only [ExecCost.add, hbl, ORACLE_QUERY_RISCV_CYCLES]; rfl

/-- Odd leaf (`s6 = 2 * pair + 1`): branches to `bbo_odd` (`[46]`), loads `(a4, a5)` from `ODD_SEED`,
    and falls through to `bbo_seed_ok` (`[50]`). -/
theorem bboOddSeed_spec (pair : Nat) (s1Nd : Node) (hp : pair < 32)
    (s : MachineState)
    (hpc : s.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 10))
    (hs6 : s.getReg .x22 = BitVec.ofNat 64 (2 * pair + 1))
    (hodd0 : s.getMem ADDR_ODD_SEED = nodeLo0 s1Nd)
    (hodd1 : s.getMem (ADDR_ODD_SEED + 8#64) = nodeLo1 s1Nd) :
    ∃ t : MachineState,
      Steps WidthHooks.signMirror s 6 6 t ∧
      t.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 50) ∧
      t.getReg .x14 = nodeLo0 s1Nd ∧
      t.getReg .x15 = nodeLo1 s1Nd ∧
      RegsPreserved [.x5, .x6, .x14, .x15] s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have hsubPar : CodeAt WidthHooks.signMirror (SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 10)) bboBlkParity :=
    CodeAt.sub ownerAt 10 2 (by rw [bboCode_len]; omega)
  have hsubOdd : CodeAt WidthHooks.signMirror (SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 46)) bboBlkOdd :=
    CodeAt.sub ownerAt 46 4 (by rw [bboCode_len]; omega)
  have hst0 := symRun_reloc bboSymParity bboIndepParity hsubPar s hpc
    (by simp only [Result.obligs, bboSymParity.res, Oblig.all])
  set s1 := bboSymParity.res.st.toState s
    (bboSymParity.res.pc.eval s + (SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 10) - 0x1000#64))
  have hpc1 : s1.pc = SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 46) := by
    simp only [s1, SymState.toState_pc, bboSymParity.res, E.eval, CmpOp.eval, BinOp.eval, hs6]
    rw [bv_and1_eq_mod2 (by omega), show (2 * pair + 1) % 2 = 1 by omega]; decide
  have hr0 : RegsPreserved [.x5] s s1 := SymState.regsPreserved bboPresParity s _
  have hm0 : ∀ a, s1.getMem a = s.getMem a := SymState.memEq_of_nil bboMemNilParity s _
  have hst1 := symRun_reloc bboSymOdd bboIndepOdd hsubOdd s1 hpc1
    (by simp only [Result.obligs, bboSymOdd.res, Oblig.all])
  set t := bboSymOdd.res.st.toState s1
    (bboSymOdd.res.pc.eval s1 + (SG_PC_bgs_build_owner + BitVec.ofNat 64 (4 * 46) - 0x1000#64))
  have hr1 : RegsPreserved [.x6, .x14, .x15] s1 t := SymState.regsPreserved bboPresOdd s1 _
  have hm1 : ∀ a, t.getMem a = s1.getMem a := SymState.memEq_of_nil bboMemNilOdd s1 _
  refine ⟨t, Steps.of_eq (hst0.trans hst1) rfl rfl, ?_, ?_, ?_,
    hr0.trans hr1 (by decide) (by decide), fun a => (hm1 a).trans (hm0 a)⟩
  · dsimp only [t]; rw [SymState.toState_pc]; dsimp only [bboSymOdd.res, E.eval]; decide
  · dsimp only [t]; rw [SymState.toState_getReg]; dsimp only [bboSymOdd.res, RegFile.get, E.eval]
    rw [hm0]; exact hodd0
  · dsimp only [t]; rw [SymState.toState_getReg]; dsimp only [bboSymOdd.res, RegFile.get, E.eval]
    rw [hm0]; exact hodd1


#print axioms bboEvenPrf_spec
end ShrincsGolfCandidate.Bgs4.Machine.WidthOwnerBase
