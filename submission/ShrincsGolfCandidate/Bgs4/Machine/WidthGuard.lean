import ShrincsGolfCandidate.Bgs4.Machine.WidthLiftChain
import ShrincsGolfCandidate.Bgs4.Machine.WidthLiftExists
import ShrincsGolfCandidate.Bgs4.Machine.BgsTree

namespace ShrincsGolfCandidate.Bgs4.Machine.WidthGuard
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec Rv Base Images Wire Scheme Codebook BgsTree
open private begBlkFullEpi begBlkFullPre begBlkPrologue begBlkSaveEpi begBlkSaveMid begBlkSavePre1 begBlkSavePre2 begCodeLit begCode_eq begCode_len begIndepFullEpi begIndepFullPre begIndepPrologue begIndepSaveEpi begIndepSaveMid begIndepSavePre1 begIndepSavePre2 begMemNilFullEpi begMemNilFullPre begMemNilSaveEpi begMemNilSaveMid begMemNilSavePre2 begPresFullEpi begPresFullPre begPresPrologue begPresSaveEpi begPresSaveMid begPresSavePre1 begPresSavePre2 begRetFull begRetSave bv_add_neg48_toNat bv_add_small_toNat bv_and_not1_of_even bv_neg48_add48 stack48_accessValid from ShrincsGolfCandidate.Bgs4.Machine.BgsTree
set_option maxRecDepth 7000
set_option maxHeartbeats 1500000
set_option linter.unusedVariables false
class Layout (old : Image) : Prop where
  guard : CodeAt old SG_PC_bgs_edge_guard bgsEdgeGuardCode
  chain : CodeAt old SG_PC_run_chain runChainCode
  save : CodeAt old SG_PC_write_sig_node writeSigNodeCode
variable {mirror : Image} [la : Layout mirror] [M : WidthLift.Mirror mirror]
variable [g : WidthLift.Gate mirror (SG_PC_run_chain+92#64)]
include la M g
private theorem codeAt_begLit : CodeAt mirror SG_PC_bgs_edge_guard begCodeLit :=
  begCode_eq ▸ (la.guard)

private theorem begCallRC1 : ∀ s, s.pc = SG_PC_bgs_edge_guard + BitVec.ofNat 64 (4 * 10) →
    Steps mirror s 1 1 ((s.setReg .x1 (SG_PC_bgs_edge_guard + BitVec.ofNat 64 (4 * 11))).setPC SG_PC_run_chain) :=
  Steps.of_jal_ra_code (codeAt_begLit (mirror:=mirror)) 10 0xf19ff0ef#32 _ rfl rfl _ _ rfl (by decide)

private theorem begCallWSN : ∀ s, s.pc = SG_PC_bgs_edge_guard + BitVec.ofNat 64 (4 * 12) →
    Steps mirror s 1 1 ((s.setReg .x1 (SG_PC_bgs_edge_guard + BitVec.ofNat 64 (4 * 13))).setPC SG_PC_write_sig_node) :=
  Steps.of_jal_ra_code (codeAt_begLit (mirror:=mirror)) 12 0xf91ff0ef#32 _ rfl rfl _ _ rfl (by decide)

private theorem begCallRC2 : ∀ s, s.pc = SG_PC_bgs_edge_guard + BitVec.ofNat 64 (4 * 18) →
    Steps mirror s 1 1 ((s.setReg .x1 (SG_PC_bgs_edge_guard + BitVec.ofNat 64 (4 * 19))).setPC SG_PC_run_chain) :=
  Steps.of_jal_ra_code (codeAt_begLit (mirror:=mirror)) 18 0xef9ff0ef#32 _ rfl rfl _ _ rfl (by decide)

private theorem begCallRCFull : ∀ s, s.pc = SG_PC_bgs_edge_guard + BitVec.ofNat 64 (4 * 24) →
    Steps mirror s 1 1 ((s.setReg .x1 (SG_PC_bgs_edge_guard + BitVec.ofNat 64 (4 * 25))).setPC SG_PC_run_chain) :=
  Steps.of_jal_ra_code (codeAt_begLit (mirror:=mirror)) 24 0xee1ff0ef#32 _ rfl rfl _ _ rfl (by decide)

private theorem begSubPrologue : CodeAt mirror SG_PC_bgs_edge_guard begBlkPrologue := by
  simpa [begBlkPrologue] using CodeAt.sub (codeAt_begLit (mirror:=mirror)) 0 3 (by rw [begCode_len]; omega)
private theorem begSubSavePre1 : CodeAt mirror (SG_PC_bgs_edge_guard + BitVec.ofNat 64 (4 * 3)) begBlkSavePre1 :=
  CodeAt.sub (codeAt_begLit (mirror:=mirror)) 3 7 (by rw [begCode_len]; omega)
private theorem begSubSaveMid : CodeAt mirror (SG_PC_bgs_edge_guard + BitVec.ofNat 64 (4 * 11)) begBlkSaveMid :=
  CodeAt.sub (codeAt_begLit (mirror:=mirror)) 11 1 (by rw [begCode_len]; omega)
private theorem begSubSavePre2 : CodeAt mirror (SG_PC_bgs_edge_guard + BitVec.ofNat 64 (4 * 13)) begBlkSavePre2 :=
  CodeAt.sub (codeAt_begLit (mirror:=mirror)) 13 5 (by rw [begCode_len]; omega)
private theorem begSubSaveEpi : CodeAt mirror (SG_PC_bgs_edge_guard + BitVec.ofNat 64 (4 * 19)) begBlkSaveEpi :=
  CodeAt.sub (codeAt_begLit (mirror:=mirror)) 19 2 (by rw [begCode_len]; omega)
private theorem begSubFullPre : CodeAt mirror (SG_PC_bgs_edge_guard + BitVec.ofNat 64 (4 * 22)) begBlkFullPre :=
  CodeAt.sub (codeAt_begLit (mirror:=mirror)) 22 2 (by rw [begCode_len]; omega)
private theorem begSubFullEpi : CodeAt mirror (SG_PC_bgs_edge_guard + BitVec.ofNat 64 (4 * 25)) begBlkFullEpi :=
  CodeAt.sub (codeAt_begLit (mirror:=mirror)) 25 2 (by rw [begCode_len]; omega)
private theorem begPrologue_spec (s : MachineState) (hpc : s.pc = SG_PC_bgs_edge_guard)
    (hsp_al : (s.getReg .x2).toNat % 8 = 0)
    (hsp_lo : 0x3030 ≤ (s.getReg .x2).toNat)
    (hsp_hi : (s.getReg .x2).toNat ≤ MEMORY_BYTES) :
    ∃ t : MachineState,
      Steps mirror s 3 3 t ∧
      t.pc = (if BitVec.slt (s.getReg .x13) 0#64
              then SG_PC_bgs_edge_guard + BitVec.ofNat 64 (4 * 22)
              else SG_PC_bgs_edge_guard + BitVec.ofNat 64 (4 * 3)) ∧
      t.getReg .x2 = s.getReg .x2 + 0xffffffffffffffd0#64 ∧
      t.getMem (s.getReg .x2 + 0xffffffffffffffd0#64) = s.getReg .x1 ∧
      RegsPreserved [.x2] s t ∧
      MemEqOutside [((s.getReg .x2).toNat - 48, (s.getReg .x2).toNat)] s t := by
  have hsp1_nat : (s.getReg .x2 + 0xffffffffffffffd0#64).toNat = (s.getReg .x2).toNat - 48 :=
    bv_add_neg48_toNat (by omega)
  have hobl : begSymPrologue.res.obligs s := by
    simp only [Result.obligs, begSymPrologue.res, Oblig.all, Oblig.holds, Addr.eval, E.eval]
    exact accessValid_of_nat _ 8 (by rw [hsp1_nat]; omega) (by rw [hsp1_nat]; omega)
  have hst := symRun_reloc begSymPrologue begIndepPrologue (begSubPrologue (mirror:=mirror)) s hpc hobl
  refine ⟨_, hst, ?_,
    by simp only [SymState.toState_getReg, begSymPrologue.res, RegFile.get, E.eval, BinOp.eval],
    by rw [SymState.toState_getMem]; dsimp only [begSymPrologue.res, memEval, Addr.eval, E.eval]; exact if_pos rfl,
    SymState.regsPreserved begPresPrologue s _, ?_⟩
  · simp only [SymState.toState_pc, begSymPrologue.res, E.eval, CmpOp.eval]
    by_cases h : (s.getReg .x13).slt 0#64 = true
    · simp only [h, ↓reduceIte]; decide
    · simp only [h]; decide
  · intro a ha
    have h1 := ha ((s.getReg .x2).toNat - 48, (s.getReg .x2).toNat) (by simp)
    rw [SymState.toState_getMem]
    exact memEval_eq_of_ne s _ a (by
      intro kv hkv
      simp only [begSymPrologue.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
      subst hkv; dsimp only [Addr.eval, E.eval]
      intro heq; rw [heq, hsp1_nat] at h1; omega)

private theorem begFullPre_spec (s : MachineState)
    (hpc : s.pc = SG_PC_bgs_edge_guard + BitVec.ofNat 64 (4 * 22)) :
    ∃ t : MachineState,
      Steps mirror s 3 3 t ∧
      t.pc = SG_PC_run_chain ∧
      t.getReg .x1 = SG_PC_bgs_edge_guard + BitVec.ofNat 64 (4 * 25) ∧
      t.getReg .x12 = 0#64 ∧
      t.getReg .x13 = s.getReg .x12 ∧
      RegsPreserved [.x1, .x12, .x13] s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have hst0 := symRun_reloc begSymFullPre begIndepFullPre (begSubFullPre (mirror:=mirror)) s hpc trivial
  set s1 := begSymFullPre.res.st.toState s
    (begSymFullPre.res.pc.eval s + (SG_PC_bgs_edge_guard + BitVec.ofNat 64 (4 * 22) - 0x1000#64))
  have hpc1 : s1.pc = SG_PC_bgs_edge_guard + BitVec.ofNat 64 (4 * 24) := by
    simp only [s1, SymState.toState_pc, begSymFullPre.res, E.eval]; decide
  have hst1 := (begCallRCFull (mirror:=mirror)) s1 hpc1
  have hr0 : RegsPreserved [.x12, .x13] s s1 := SymState.regsPreserved begPresFullPre s _
  have hr1 : RegsPreserved [.x1] s1
      ((s1.setReg .x1 (SG_PC_bgs_edge_guard + BitVec.ofNat 64 (4 * 25))).setPC SG_PC_run_chain) :=
    (setReg_regsPreserved (by decide) s1 _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
  refine ⟨_, Steps.of_eq (hst0.trans hst1) rfl rfl, rfl,
    by rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)],
    by rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
       simp only [s1, SymState.toState_getReg, begSymFullPre.res, RegFile.get, E.eval],
    by rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
       simp only [s1, SymState.toState_getReg, begSymFullPre.res, RegFile.get, E.eval],
    hr0.trans hr1 (by decide) (by decide),
    fun a => by rw [MachineState.getMem_setPC, MachineState.getMem_setReg,
                    SymState.memEq_of_nil begMemNilFullPre s _ a]⟩

private theorem begFullEpi_spec (sp0 : Word)
    (hsp_al : sp0.toNat % 8 = 0) (hsp_lo : 0x3030 ≤ sp0.toNat) (hsp_hi : sp0.toNat ≤ MEMORY_BYTES)
    (s : MachineState) (hpc : s.pc = SG_PC_bgs_edge_guard + BitVec.ofNat 64 (4 * 25))
    (hsp : s.getReg .x2 = sp0 + 0xffffffffffffffd0#64) :
    ∃ t : MachineState,
      Steps mirror s 3 3 t ∧
      t.pc = s.getMem (sp0 + 0xffffffffffffffd0#64) &&& ~~~1#64 ∧
      t.getReg .x1 = s.getMem (sp0 + 0xffffffffffffffd0#64) ∧
      t.getReg .x2 = sp0 ∧
      RegsPreserved [.x1, .x2] s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have hobl : begSymFullEpi.res.obligs s := by
    simp only [Result.obligs, begSymFullEpi.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hsp]
    exact stack48_accessValid hsp_al hsp_lo hsp_hi (off := 0) rfl (by omega)
  have hst0 := symRun_reloc begSymFullEpi begIndepFullEpi (begSubFullEpi (mirror:=mirror)) s hpc hobl
  set s1 := begSymFullEpi.res.st.toState s
    (begSymFullEpi.res.pc.eval s + (SG_PC_bgs_edge_guard + BitVec.ofNat 64 (4 * 25) - 0x1000#64))
  have hpc1 : s1.pc = SG_PC_bgs_edge_guard + BitVec.ofNat 64 (4 * 27) := by
    simp only [s1, SymState.toState_pc, begSymFullEpi.res, E.eval]; decide
  have hst1 := Steps.of_ret (codeAt_begLit (mirror:=mirror)) 27 begRetFull s1 hpc1
  have hs1_ra : s1.getReg .x1 = s.getMem (sp0 + 0xffffffffffffffd0#64) := by
    simp only [s1, SymState.toState_getReg, begSymFullEpi.res, RegFile.get, E.eval, hsp]
  have hs1_sp : s1.getReg .x2 = sp0 := by
    simp only [s1, SymState.toState_getReg, begSymFullEpi.res, RegFile.get, E.eval, BinOp.eval, hsp]
    exact bv_neg48_add48 sp0
  have hr0 : RegsPreserved [.x1, .x2] s s1 := SymState.regsPreserved begPresFullEpi s _
  refine ⟨_, Steps.of_eq (hst0.trans hst1) rfl rfl,
    by change s1.getReg .x1 &&& ~~~1#64 = _; rw [hs1_ra],
    by rw [MachineState.getReg_setPC, hs1_ra],
    by rw [MachineState.getReg_setPC, hs1_sp],
    hr0.trans (setPC_regsPreserved [] s1 _) (fun _ h => h) (by simp),
    fun a => by rw [MachineState.getMem_setPC, SymState.memEq_of_nil begMemNilFullEpi s _ a]⟩

private theorem begSavePre1_spec (sp0 : Word)
    (hsp_al : sp0.toNat % 8 = 0) (hsp_lo : 0x3030 ≤ sp0.toNat) (hsp_hi : sp0.toNat ≤ MEMORY_BYTES)
    (s : MachineState) (hpc : s.pc = SG_PC_bgs_edge_guard + BitVec.ofNat 64 (4 * 3))
    (hsp : s.getReg .x2 = sp0 + 0xffffffffffffffd0#64) :
    ∃ t : MachineState,
      Steps mirror s 8 8 t ∧
      t.pc = SG_PC_run_chain ∧
      t.getReg .x1 = SG_PC_bgs_edge_guard + BitVec.ofNat 64 (4 * 11) ∧
      t.getReg .x12 = 0#64 ∧
      t.getReg .x13 = s.getReg .x12 - s.getReg .x13 ∧
      t.getMem (sp0 + 0xffffffffffffffd0#64) = s.getMem (sp0 + 0xffffffffffffffd0#64) ∧
      t.getMem (sp0 + 0xffffffffffffffd0#64 + 8#64) = s.getReg .x10 ∧
      t.getMem (sp0 + 0xffffffffffffffd0#64 + 16#64) = s.getReg .x11 ∧
      t.getMem (sp0 + 0xffffffffffffffd0#64 + 24#64) = s.getReg .x12 ∧
      t.getMem (sp0 + 0xffffffffffffffd0#64 + 32#64) = s.getReg .x13 ∧
      t.getMem (sp0 + 0xffffffffffffffd0#64 + 40#64) = s.getReg .x17 ∧
      RegsPreserved [.x1, .x12, .x13] s t ∧
      MemEqOutside [(sp0.toNat - 48, sp0.toNat)] s t := by
  set sp1 := sp0 + 0xffffffffffffffd0#64
  have hsp1_nat : sp1.toNat = sp0.toNat - 48 := bv_add_neg48_toNat (by omega)
  have hobl : begSymSavePre1.res.obligs s := by
    simp only [Result.obligs, begSymSavePre1.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hsp]
    exact ⟨stack48_accessValid hsp_al hsp_lo hsp_hi (off := 40) rfl (by omega),
           stack48_accessValid hsp_al hsp_lo hsp_hi (off := 32) rfl (by omega),
           stack48_accessValid hsp_al hsp_lo hsp_hi (off := 24) rfl (by omega),
           stack48_accessValid hsp_al hsp_lo hsp_hi (off := 16) rfl (by omega),
           stack48_accessValid hsp_al hsp_lo hsp_hi (off := 8)  rfl (by omega)⟩
  have hst0 := symRun_reloc begSymSavePre1 begIndepSavePre1 (begSubSavePre1 (mirror:=mirror)) s hpc hobl
  set s1 := begSymSavePre1.res.st.toState s
    (begSymSavePre1.res.pc.eval s + (SG_PC_bgs_edge_guard + BitVec.ofNat 64 (4 * 3) - 0x1000#64))
  have hpc1 : s1.pc = SG_PC_bgs_edge_guard + BitVec.ofNat 64 (4 * 10) := by
    simp only [s1, SymState.toState_pc, begSymSavePre1.res, E.eval]; decide
  have hst1 := (begCallRC1 (mirror:=mirror)) s1 hpc1
  have hr0 : RegsPreserved [.x12, .x13] s s1 := SymState.regsPreserved begPresSavePre1 s _
  have hr1 : RegsPreserved [.x1] s1
      ((s1.setReg .x1 (SG_PC_bgs_edge_guard + BitVec.ofNat 64 (4 * 11))).setPC SG_PC_run_chain) :=
    (setReg_regsPreserved (by decide) s1 _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
  have hstk_ne : ∀ (a b : Nat), a ≤ 40 → b ≤ 40 → a ≠ b →
      sp1 + BitVec.ofNat 64 a ≠ sp1 + BitVec.ofNat 64 b := by
    intro a b ha hb hne heq
    have h1 := congrArg BitVec.toNat heq
    rw [bv_add_small_toNat (w := sp1) (k := a) (by rw [hsp1_nat]; have := sp0.isLt; simp [MEMORY_BYTES] at hsp_hi; omega),
        bv_add_small_toNat (w := sp1) (k := b) (by rw [hsp1_nat]; have := sp0.isLt; simp [MEMORY_BYTES] at hsp_hi; omega)] at h1
    omega
  have hstk_ne0 : ∀ (b : Nat), 0 < b → b ≤ 40 → sp1 ≠ sp1 + BitVec.ofNat 64 b := by
    intro b hb1 hb2 heq
    have h1 := congrArg BitVec.toNat heq
    rw [bv_add_small_toNat (w := sp1) (k := b) (by rw [hsp1_nat]; have := sp0.isLt; simp [MEMORY_BYTES] at hsp_hi; omega)] at h1
    omega
  have hstk_ne0' : ∀ (b : Nat), 0 < b → b ≤ 40 →
      sp1 ≠ Addr.eval s ⟨some (.reg .x2), BitVec.ofNat 64 b⟩ :=
    fun b hb1 hb2 => by dsimp only [Addr.eval, E.eval]; rw [hsp]; exact hstk_ne0 b hb1 hb2
  have hstk_ne' : ∀ (a b : Nat), a ≤ 40 → b ≤ 40 → a ≠ b →
      sp1 + BitVec.ofNat 64 a ≠ Addr.eval s ⟨some (.reg .x2), BitVec.ofNat 64 b⟩ :=
    fun a b ha hb hne => by dsimp only [Addr.eval, E.eval]; rw [hsp]; exact hstk_ne a b ha hb hne
  have hstk_eq' : ∀ (a : Nat),
      sp1 + BitVec.ofNat 64 a = Addr.eval s ⟨some (.reg .x2), BitVec.ofNat 64 a⟩ :=
    fun a => by dsimp only [Addr.eval, E.eval]; rw [hsp]
  refine ⟨_, Steps.of_eq (hst0.trans hst1) rfl rfl, rfl,
    by rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)],
    by rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
       simp only [s1, SymState.toState_getReg, begSymSavePre1.res, RegFile.get, E.eval],
    by rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
       simp only [s1, SymState.toState_getReg, begSymSavePre1.res, RegFile.get, E.eval, BinOp.eval],
    by rw [MachineState.getMem_setPC, MachineState.getMem_setReg, SymState.toState_getMem]
       dsimp only [s1, begSymSavePre1.res, memEval]
       rw [if_neg (hstk_ne0' 40 (by omega) (by omega)), if_neg (hstk_ne0' 32 (by omega) (by omega)),
           if_neg (hstk_ne0' 24 (by omega) (by omega)), if_neg (hstk_ne0' 16 (by omega) (by omega)),
           if_neg (hstk_ne0' 8 (by omega) (by omega))],
    by rw [MachineState.getMem_setPC, MachineState.getMem_setReg, SymState.toState_getMem]
       dsimp only [s1, begSymSavePre1.res, memEval]
       rw [if_neg (hstk_ne' 8 40 (by omega) (by omega) (by omega)),
           if_neg (hstk_ne' 8 32 (by omega) (by omega) (by omega)),
           if_neg (hstk_ne' 8 24 (by omega) (by omega) (by omega)),
           if_neg (hstk_ne' 8 16 (by omega) (by omega) (by omega)),
           if_pos (hstk_eq' 8)]; rfl,
    by rw [MachineState.getMem_setPC, MachineState.getMem_setReg, SymState.toState_getMem]
       dsimp only [s1, begSymSavePre1.res, memEval]
       rw [if_neg (hstk_ne' 16 40 (by omega) (by omega) (by omega)),
           if_neg (hstk_ne' 16 32 (by omega) (by omega) (by omega)),
           if_neg (hstk_ne' 16 24 (by omega) (by omega) (by omega)),
           if_pos (hstk_eq' 16)]; rfl,
    by rw [MachineState.getMem_setPC, MachineState.getMem_setReg, SymState.toState_getMem]
       dsimp only [s1, begSymSavePre1.res, memEval]
       rw [if_neg (hstk_ne' 24 40 (by omega) (by omega) (by omega)),
           if_neg (hstk_ne' 24 32 (by omega) (by omega) (by omega)),
           if_pos (hstk_eq' 24)]; rfl,
    by rw [MachineState.getMem_setPC, MachineState.getMem_setReg, SymState.toState_getMem]
       dsimp only [s1, begSymSavePre1.res, memEval]
       rw [if_neg (hstk_ne' 32 40 (by omega) (by omega) (by omega)),
           if_pos (hstk_eq' 32)]; rfl,
    by rw [MachineState.getMem_setPC, MachineState.getMem_setReg, SymState.toState_getMem]
       dsimp only [s1, begSymSavePre1.res, memEval]
       rw [if_pos (hstk_eq' 40)]; rfl,
    hr0.trans hr1 (by decide) (by decide), ?_⟩
  intro a ha
  have h1 := ha (sp0.toNat - 48, sp0.toNat) (by simp)
  rw [MachineState.getMem_setPC, MachineState.getMem_setReg, SymState.toState_getMem]
  exact memEval_eq_of_ne s _ a (by
    intro kv hkv
    simp only [begSymSavePre1.res, List.mem_cons, List.not_mem_nil, or_false] at hkv
    rcases hkv with rfl | rfl | rfl | rfl | rfl <;>
      (dsimp only [Addr.eval, E.eval]; rw [hsp]; intro heq; rw [heq] at h1
       rw [bv_add_small_toNat (w := sp1) (by rw [hsp1_nat]; have := sp0.isLt; simp [MEMORY_BYTES] at hsp_hi; omega),
           hsp1_nat] at h1; omega))

private theorem begSaveMid_spec (sp0 : Word)
    (hsp_al : sp0.toNat % 8 = 0) (hsp_lo : 0x3030 ≤ sp0.toNat) (hsp_hi : sp0.toNat ≤ MEMORY_BYTES)
    (s : MachineState) (hpc : s.pc = SG_PC_bgs_edge_guard + BitVec.ofNat 64 (4 * 11))
    (hsp : s.getReg .x2 = sp0 + 0xffffffffffffffd0#64) :
    ∃ t : MachineState,
      Steps mirror s 2 2 t ∧
      t.pc = SG_PC_write_sig_node ∧
      t.getReg .x1 = SG_PC_bgs_edge_guard + BitVec.ofNat 64 (4 * 13) ∧
      t.getReg .x10 = s.getMem (sp0 + 0xffffffffffffffd0#64 + 40#64) ∧
      RegsPreserved [.x1, .x10] s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have hobl : begSymSaveMid.res.obligs s := by
    simp only [Result.obligs, begSymSaveMid.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hsp]
    exact stack48_accessValid hsp_al hsp_lo hsp_hi (off := 40) rfl (by omega)
  have hst0 := symRun_reloc begSymSaveMid begIndepSaveMid (begSubSaveMid (mirror:=mirror)) s hpc hobl
  set s1 := begSymSaveMid.res.st.toState s
    (begSymSaveMid.res.pc.eval s + (SG_PC_bgs_edge_guard + BitVec.ofNat 64 (4 * 11) - 0x1000#64))
  have hpc1 : s1.pc = SG_PC_bgs_edge_guard + BitVec.ofNat 64 (4 * 12) := by
    simp only [s1, SymState.toState_pc, begSymSaveMid.res, E.eval]; decide
  have hst1 := (begCallWSN (mirror:=mirror)) s1 hpc1
  have hr0 : RegsPreserved [.x10] s s1 := SymState.regsPreserved begPresSaveMid s _
  have hr1 : RegsPreserved [.x1] s1
      ((s1.setReg .x1 (SG_PC_bgs_edge_guard + BitVec.ofNat 64 (4 * 13))).setPC SG_PC_write_sig_node) :=
    (setReg_regsPreserved (by decide) s1 _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
  refine ⟨_, Steps.of_eq (hst0.trans hst1) rfl rfl, rfl,
    by rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)],
    by rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
       simp only [s1, SymState.toState_getReg, begSymSaveMid.res, RegFile.get, E.eval, BinOp.eval, hsp],
    hr0.trans hr1 (by decide) (by decide),
    fun a => by rw [MachineState.getMem_setPC, MachineState.getMem_setReg,
                    SymState.memEq_of_nil begMemNilSaveMid s _ a]⟩

private theorem begSavePre2_spec (sp0 : Word)
    (hsp_al : sp0.toNat % 8 = 0) (hsp_lo : 0x3030 ≤ sp0.toNat) (hsp_hi : sp0.toNat ≤ MEMORY_BYTES)
    (s : MachineState) (hpc : s.pc = SG_PC_bgs_edge_guard + BitVec.ofNat 64 (4 * 13))
    (hsp : s.getReg .x2 = sp0 + 0xffffffffffffffd0#64) :
    ∃ t : MachineState,
      Steps mirror s 6 6 t ∧
      t.pc = SG_PC_run_chain ∧
      t.getReg .x1 = SG_PC_bgs_edge_guard + BitVec.ofNat 64 (4 * 19) ∧
      t.getReg .x10 = s.getMem (sp0 + 0xffffffffffffffd0#64 + 8#64) ∧
      t.getReg .x11 = s.getMem (sp0 + 0xffffffffffffffd0#64 + 16#64) ∧
      t.getReg .x12 = s.getMem (sp0 + 0xffffffffffffffd0#64 + 24#64) - s.getMem (sp0 + 0xffffffffffffffd0#64 + 32#64) ∧
      t.getReg .x13 = s.getMem (sp0 + 0xffffffffffffffd0#64 + 32#64) ∧
      RegsPreserved [.x1, .x10, .x11, .x12, .x13] s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have hobl : begSymSavePre2.res.obligs s := by
    simp only [Result.obligs, begSymSavePre2.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hsp]
    exact ⟨stack48_accessValid hsp_al hsp_lo hsp_hi (off := 32) rfl (by omega),
           stack48_accessValid hsp_al hsp_lo hsp_hi (off := 24) rfl (by omega),
           stack48_accessValid hsp_al hsp_lo hsp_hi (off := 16) rfl (by omega),
           stack48_accessValid hsp_al hsp_lo hsp_hi (off := 8)  rfl (by omega)⟩
  have hst0 := symRun_reloc begSymSavePre2 begIndepSavePre2 (begSubSavePre2 (mirror:=mirror)) s hpc hobl
  set s1 := begSymSavePre2.res.st.toState s
    (begSymSavePre2.res.pc.eval s + (SG_PC_bgs_edge_guard + BitVec.ofNat 64 (4 * 13) - 0x1000#64))
  have hpc1 : s1.pc = SG_PC_bgs_edge_guard + BitVec.ofNat 64 (4 * 18) := by
    simp only [s1, SymState.toState_pc, begSymSavePre2.res, E.eval]; decide
  have hst1 := (begCallRC2 (mirror:=mirror)) s1 hpc1
  have hr0 : RegsPreserved [.x10, .x11, .x12, .x13] s s1 := SymState.regsPreserved begPresSavePre2 s _
  have hr1 : RegsPreserved [.x1] s1
      ((s1.setReg .x1 (SG_PC_bgs_edge_guard + BitVec.ofNat 64 (4 * 19))).setPC SG_PC_run_chain) :=
    (setReg_regsPreserved (by decide) s1 _).trans (setPC_regsPreserved [] _ _) (fun _ h => h) (by simp)
  refine ⟨_, Steps.of_eq (hst0.trans hst1) rfl rfl, rfl,
    by rw [MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide)],
    by rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
       simp only [s1, SymState.toState_getReg, begSymSavePre2.res, RegFile.get, E.eval, BinOp.eval, hsp],
    by rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
       simp only [s1, SymState.toState_getReg, begSymSavePre2.res, RegFile.get, E.eval, BinOp.eval, hsp],
    by rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
       simp only [s1, SymState.toState_getReg, begSymSavePre2.res, RegFile.get, E.eval, BinOp.eval, hsp],
    by rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ _ _ _ (by decide)]
       simp only [s1, SymState.toState_getReg, begSymSavePre2.res, RegFile.get, E.eval, BinOp.eval, hsp],
    hr0.trans hr1 (by decide) (by decide),
    fun a => by rw [MachineState.getMem_setPC, MachineState.getMem_setReg,
                    SymState.memEq_of_nil begMemNilSavePre2 s _ a]⟩

private theorem begSaveEpi_spec (sp0 : Word)
    (hsp_al : sp0.toNat % 8 = 0) (hsp_lo : 0x3030 ≤ sp0.toNat) (hsp_hi : sp0.toNat ≤ MEMORY_BYTES)
    (s : MachineState) (hpc : s.pc = SG_PC_bgs_edge_guard + BitVec.ofNat 64 (4 * 19))
    (hsp : s.getReg .x2 = sp0 + 0xffffffffffffffd0#64) :
    ∃ t : MachineState,
      Steps mirror s 3 3 t ∧
      t.pc = s.getMem (sp0 + 0xffffffffffffffd0#64) &&& ~~~1#64 ∧
      t.getReg .x1 = s.getMem (sp0 + 0xffffffffffffffd0#64) ∧
      t.getReg .x2 = sp0 ∧
      RegsPreserved [.x1, .x2] s t ∧
      (∀ a, t.getMem a = s.getMem a) := by
  have hobl : begSymSaveEpi.res.obligs s := by
    simp only [Result.obligs, begSymSaveEpi.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, hsp]
    exact stack48_accessValid hsp_al hsp_lo hsp_hi (off := 0) rfl (by omega)
  have hst0 := symRun_reloc begSymSaveEpi begIndepSaveEpi (begSubSaveEpi (mirror:=mirror)) s hpc hobl
  set s1 := begSymSaveEpi.res.st.toState s
    (begSymSaveEpi.res.pc.eval s + (SG_PC_bgs_edge_guard + BitVec.ofNat 64 (4 * 19) - 0x1000#64))
  have hpc1 : s1.pc = SG_PC_bgs_edge_guard + BitVec.ofNat 64 (4 * 21) := by
    simp only [s1, SymState.toState_pc, begSymSaveEpi.res, E.eval]; decide
  have hst1 := Steps.of_ret (codeAt_begLit (mirror:=mirror)) 21 begRetSave s1 hpc1
  have hs1_ra : s1.getReg .x1 = s.getMem (sp0 + 0xffffffffffffffd0#64) := by
    simp only [s1, SymState.toState_getReg, begSymSaveEpi.res, RegFile.get, E.eval, hsp]
  have hs1_sp : s1.getReg .x2 = sp0 := by
    simp only [s1, SymState.toState_getReg, begSymSaveEpi.res, RegFile.get, E.eval, BinOp.eval, hsp]
    exact bv_neg48_add48 sp0
  have hr0 : RegsPreserved [.x1, .x2] s s1 := SymState.regsPreserved begPresSaveEpi s _
  refine ⟨_, Steps.of_eq (hst0.trans hst1) rfl rfl,
    by change s1.getReg .x1 &&& ~~~1#64 = _; rw [hs1_ra],
    by rw [MachineState.getReg_setPC, hs1_ra],
    by rw [MachineState.getReg_setPC, hs1_sp],
    hr0.trans (setPC_regsPreserved [] s1 _) (fun _ h => h) (by simp),
    fun a => by rw [MachineState.getMem_setPC, SymState.memEq_of_nil begMemNilSaveEpi s _ a]⟩

/-- Exact lockstep simulation of `bgs_edge_guard` (`0x1a70#64`, `28` insns) against `Scheme.bgsGuardWithSave`. -/
theorem bgsEdgeGuard_spec
    (pos layer owner depth nodeIdx cap sigIdx : Nat)
    (saveE : Option Nat) (nd : Node)
    (hl : layer < 16) (hni : nodeIdx < 4096) (hd : depth < 32) (hcap : cap ≤ 128)
    (s : MachineState) (hpc : s.pc = SG_PC_bgs_edge_guard)
    (hsp_al : (s.getReg .x2).toNat % 8 = 0)
    (hsp_lo : 0x3030 ≤ (s.getReg .x2).toNat)
    (hsp_hi : (s.getReg .x2).toNat ≤ MEMORY_BYTES)
    (ha0 : s.getReg .x10 = packHdr0 TAG_CIRCUIT KIND_BGS_GUARD layer nodeIdx depth 0 0)
    (ha1 : s.getReg .x11 = BitVec.ofNat 64 (bgsWord1 pos 0 owner))
    (ha2 : s.getReg .x12 = BitVec.ofNat 64 cap)
    (ha4 : s.getReg .x14 = nodeLo0 nd)
    (ha5 : s.getReg .x15 = nodeLo1 nd)
    (ha6 : s.getReg .x16 = BitVec.ofNat 64 (nodeHiBit nd))
    (hsave : match saveE with
      | none => s.getReg .x13 = 0xffffffffffffffff#64
      | some v =>
          v ≤ cap ∧
          s.getReg .x13 = BitVec.ofNat 64 v ∧
          s.getReg .x17 = BitVec.ofNat 64 sigIdx ∧
          sigIdx < TOTAL_NODES ∧
          SigHiZero s sigIdx (sigIdx + 1)) :
    WidthLift.Run (WidthLift.physical mirror) s (bgsGuardWithSave pos layer owner depth nodeIdx cap saveE nd)
      (66 + 18 * cap)
      (fun t res cost =>
        t.pc = s.getReg .x1 &&& ~~~1#64 ∧
        t.getReg .x14 = nodeLo0 res.1 ∧
        t.getReg .x15 = nodeLo1 res.1 ∧
        t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit res.1) ∧
        RegsPreserved bgsEdgeGuardClob s t ∧
        (match saveE with
          | none =>
              res.2 = none ∧
              MemEqOutside (bgsEdgeGuardMem (s.getReg .x2)) s t ∧
              SigRegionPreserved sigIdx sigIdx s t
          | some _ =>
              ∃ mid, res.2 = some mid ∧
              SigNodeAt t sigIdx mid ∧
              SigRegionPreserved sigIdx (sigIdx + 1) s t ∧
              MemAlignedEqOutside ((0x0060, 0x0bf8) :: bgsEdgeGuardMem (s.getReg .x2)) s t) ∧
        cost.steps ≤ (if saveE.isNone then 23 + 18 * cap else 66 + 18 * cap) ∧
        cost.cycles ≤ (if saveE.isNone then 23 + 147 * cap else 66 + 147 * cap) ∧
        cost.blocks = cap ∧
        cost.calls = cap) := by
  set sp0 := s.getReg .x2
  set sp1 := sp0 + 0xffffffffffffffd0#64
  have hsp1_nat : sp1.toNat = sp0.toNat - 48 := bv_add_neg48_toNat (by omega)
  obtain ⟨s1, hstP, hs1_pc, hs1_sp, hs1_m0, hregsP, hmemP⟩ := (begPrologue_spec (mirror:=mirror)) s hpc hsp_al hsp_lo hsp_hi
  cases saveE with
  | none =>
    have hpc1 : s1.pc = SG_PC_bgs_edge_guard + BitVec.ofNat 64 (4 * 22) := by
      simpa [hsave] using hs1_pc
    obtain ⟨s2, hstFP, hs2_pc, hs2_ra, hs2_a2, hs2_a3, hregsFP, hmemFP⟩ := (begFullPre_spec (mirror:=mirror)) s1 hpc1
    have hregs_s2 : RegsPreserved [.x1, .x2, .x12, .x13] s s2 :=
      hregsP.trans hregsFP (by decide) (by decide)
    have hPreSteps : Steps mirror s 6 6 s2 := Steps.of_eq (hstP.trans hstFP) rfl rfl
    have hRC := WidthLiftChain.runChain_spec (la.chain) KIND_BGS_GUARD layer (bgsWord1 pos 0 owner)
      nodeIdx depth 0 cap nd (by decide) hl hni hd (by omega) s2 hs2_pc
      (by rw [hregs_s2 .x10 (by decide), ha0])
      (by rw [hregs_s2 .x11 (by decide), ha1])
      hs2_a2
      (by rw [hs2_a3, hregsP .x12 (by decide), ha2])
      (by rw [hregs_s2 .x14 (by decide), ha4])
      (by rw [hregs_s2 .x15 (by decide), ha5])
      (by rw [hregs_s2 .x16 (by decide), ha6])
    rw [chainWireM_eq_bgsGuardChainM] at hRC
    have hRun1 := WidthLift.Mirror.steps_then hPreSteps hRC
    have hFinal := WidthLift.Mirror.then_exists
      (Q := fun u _ _ t =>
        t.pc = u.getMem sp1 &&& ~~~1#64 ∧
        t.getReg .x1 = u.getMem sp1 ∧
        t.getReg .x2 = sp0 ∧
        RegsPreserved [.x1, .x2] u t ∧
        (∀ a, t.getMem a = u.getMem a))
      (k := 3) (cyc := 3) hRun1
      (fun u _ _ ⟨_, ⟨hupc, _, _, _, hregsRC, _, _⟩, _, _⟩ _ => by
        have hupc' : u.pc = SG_PC_bgs_edge_guard + BitVec.ofNat 64 (4 * 25) := by
          rw [hupc, hs2_ra]; exact bv_and_not1_of_even (by decide)
        have hu_sp : u.getReg .x2 = sp1 := by
          rw [hregsRC .x2 (by decide), hregsFP .x2 (by decide), hs1_sp]
        exact (begFullEpi_spec (mirror:=mirror)) sp0 hsp_al hsp_lo hsp_hi u hupc' hu_sp)
    unfold bgsGuardWithSave
    rw [show (do let e ← bgsGuardChainM pos layer owner depth nodeIdx 0 cap nd; pure (e, (none : Option Node))) =
        (fun e => (e, (none : Option Node))) <$> bgsGuardChainM pos layer owner depth nodeIdx 0 cap nd by
      rw [map_eq_pure_bind]]
    refine (WidthLift.Run.map (fun e => (e, (none : Option Node))) hFinal).conseq (m₂ := 66 + 18 * cap) (by omega) ?_
    rintro t res cost ⟨e, ⟨u, c1, ⟨cRC, ⟨_, hu14, hu15, hu16, hregsRC, hmemRC, hcRC⟩, _, rfl⟩, _,
      ⟨htpc, htra, htsp, hregsE, hmemE⟩, rfl⟩, rfl⟩ _
    have hu_m0 : u.getMem sp1 = s.getReg .x1 := by
      rw [hmemRC sp1 (by intro r hr; simp [runChainMem] at hr; rw [hsp1_nat]; rcases hr with rfl | rfl <;> omega),
        hmemFP sp1, hs1_m0]
    have hmem_all : MemEqOutside (bgsEdgeGuardMem sp0) s t := fun a ha => by
      rw [hmemE a,
        hmemRC a (by intro r hr; simp [runChainMem] at hr; rcases hr with rfl | rfl
                     · exact ha (0x1000, 0x1040) (by simp [bgsEdgeGuardMem])
                     · exact ha (0x1200, 0x1220) (by simp [bgsEdgeGuardMem])),
        hmemFP a, hmemP a (by intro r hr; simp at hr; subst hr; exact ha (sp0.toNat - 48, sp0.toNat) (by simp [bgsEdgeGuardMem]))]
    refine ⟨by rw [htpc, hu_m0],
      by rw [hregsE .x14 (by decide), hu14],
      by rw [hregsE .x15 (by decide), hu15],
      by rw [hregsE .x16 (by decide), hu16],
      ?_, ⟨rfl, hmem_all, SigRegionPreserved.of_memEqOutside hmem_all (by
        intro r hr; simp [bgsEdgeGuardMem] at hr; rcases hr with rfl | rfl | rfl <;> omega)⟩,
      ?_, ?_, ?_, ?_⟩
    · intro r hr
      by_cases hr1 : r = .x1
      · subst hr1; rw [htra, hu_m0]
      · by_cases hr2 : r = .x2
        · subst hr2; exact htsp
        · rw [hregsE r (by simp [hr1, hr2]), hregsRC r hr,
            hregs_s2 r (by simp only [List.mem_cons, List.not_mem_nil, or_false]; intro hm
                           rcases hm with rfl | rfl | rfl | rfl
                           · exact hr1 rfl
                           · exact hr2 rfl
                           · exact hr (by decide)
                           · exact hr (by decide))]
    · simp only [Option.isNone_none, ↓reduceIte, ExecCost.add, hcRC]; split_ifs <;> dsimp only <;> omega
    · simp only [Option.isNone_none, ↓reduceIte, ExecCost.add, hcRC]; split_ifs <;> dsimp only <;> omega
    · simp only [ExecCost.add, hcRC]; split_ifs <;> dsimp only <;> omega
    · simp only [ExecCost.add, hcRC]; split_ifs <;> dsimp only <;> omega
  | some v =>
    rcases hsave with ⟨hv_le, ha3, ha7, hsig_lt, hhz⟩
    have hslt0 : BitVec.slt (BitVec.ofNat 64 v) 0#64 = false := by
      rw [show (0#64 : Word) = BitVec.ofNat 64 0 from rfl, bv_ofNat_slt (by omega) (by decide)]; rfl
    have hpc1 : s1.pc = SG_PC_bgs_edge_guard + BitVec.ofNat 64 (4 * 3) := by
      simpa [ha3, hslt0] using hs1_pc
    obtain ⟨s2, hstSP1, hs2_pc, hs2_ra, hs2_a2, hs2_a3,
      hs2_m0, hs2_m8, hs2_m16, hs2_m24, hs2_m32, hs2_m40, hregsSP1, hmemSP1⟩ :=
      (begSavePre1_spec (mirror:=mirror)) sp0 hsp_al hsp_lo hsp_hi s1 hpc1 hs1_sp
    have hregs_s2 : RegsPreserved [.x1, .x2, .x12, .x13] s s2 :=
      hregsP.trans hregsSP1 (by decide) (by decide)
    have hmem_s_s2 : MemEqOutside [(sp0.toNat - 48, sp0.toNat)] s s2 := hmemP.trans hmemSP1
    have hPre1Steps : Steps mirror s 11 11 s2 := Steps.of_eq (hstP.trans hstSP1) rfl rfl
    have hRC1 := WidthLiftChain.runChain_spec (la.chain) KIND_BGS_GUARD layer (bgsWord1 pos 0 owner)
      nodeIdx depth 0 (cap - v) nd (by decide) hl hni hd (by omega) s2 hs2_pc
      (by rw [hregs_s2 .x10 (by decide), ha0])
      (by rw [hregs_s2 .x11 (by decide), ha1])
      hs2_a2
      (by rw [hs2_a3, hregsP .x12 (by decide), hregsP .x13 (by decide), ha2, ha3]
          exact bv_ofNat_sub hv_le (by omega))
      (by rw [hregs_s2 .x14 (by decide), ha4])
      (by rw [hregs_s2 .x15 (by decide), ha5])
      (by rw [hregs_s2 .x16 (by decide), ha6])
    rw [chainWireM_eq_bgsGuardChainM] at hRC1
    have hRun1 := WidthLift.Mirror.steps_then hPre1Steps hRC1
    unfold bgsGuardWithSave
    dsimp only
    refine (WidthLift.Run.bind
      (ideal₂ := fun mid => do
        let e ← bgsGuardChainM pos layer owner depth nodeIdx (cap - v) v mid
        pure (e, some mid))
      (m₂ := 41 + 18 * v)
      (P₂ := fun _ mid _ t res c2 =>
        t.pc = s.getReg .x1 &&& ~~~1#64 ∧
        t.getReg .x14 = nodeLo0 res.1 ∧
        t.getReg .x15 = nodeLo1 res.1 ∧
        t.getReg .x16 = BitVec.ofNat 64 (nodeHiBit res.1) ∧
        RegsPreserved bgsEdgeGuardClob s t ∧
        res.2 = some mid ∧
        SigNodeAt t sigIdx mid ∧
        SigRegionPreserved sigIdx (sigIdx + 1) s t ∧
        MemAlignedEqOutside ((0x0060, 0x0bf8) :: bgsEdgeGuardMem sp0) s t ∧
        c2.steps ≤ 41 + 18 * v ∧
        c2.cycles ≤ 41 + 147 * v ∧
        c2.blocks = v ∧
        c2.calls = v)
      hRun1 (fun u1 mid _ ⟨_, ⟨hu1_pc, hu1_14, hu1_15, hu1_16, hregsRC1, hmemRC1, _⟩, _, _⟩ _ => by
        have hu1_pc' : u1.pc = SG_PC_bgs_edge_guard + BitVec.ofNat 64 (4 * 11) := by
          rw [hu1_pc, hs2_ra]; exact bv_and_not1_of_even (by decide)
        have hu1_sp : u1.getReg .x2 = sp1 := by
          rw [hregsRC1 .x2 (by decide), hregsSP1 .x2 (by decide), hs1_sp]
        have hu1_stk : ∀ off ≤ 40, u1.getMem (sp1 + BitVec.ofNat 64 off) = s2.getMem (sp1 + BitVec.ofNat 64 off) := by
          intro off hoff
          exact hmemRC1 _ (by
            intro r hr; simp [runChainMem] at hr
            rw [bv_add_small_toNat (w := sp1) (k := off) (by rw [hsp1_nat]; have := sp0.isLt; simp [MEMORY_BYTES] at hsp_hi; omega), hsp1_nat]
            rcases hr with rfl | rfl <;> omega)
        have hmem_s_u1 : MemEqOutside (bgsEdgeGuardMem sp0) s u1 := fun a ha => by
          rw [hmemRC1 a (by intro r hr; simp [runChainMem] at hr; rcases hr with rfl | rfl
                            · exact ha (0x1000, 0x1040) (by simp [bgsEdgeGuardMem])
                            · exact ha (0x1200, 0x1220) (by simp [bgsEdgeGuardMem])),
            hmem_s_s2 a (by intro r hr; simp at hr; subst hr; exact ha (sp0.toNat - 48, sp0.toNat) (by simp [bgsEdgeGuardMem]))]
        have hsr_s_u1 : SigRegionPreserved sigIdx sigIdx s u1 :=
          SigRegionPreserved.of_memEqOutside hmem_s_u1 (by
            intro r hr; simp [bgsEdgeGuardMem] at hr; rcases hr with rfl | rfl | rfl <;> omega)
        -- 4a. SaveMid + write_sig_node
        obtain ⟨u2, hstMid, hu2_pc, hu2_ra, hu2_a0, hregsMid, hmemMid⟩ :=
          (begSaveMid_spec (mirror:=mirror)) sp0 hsp_al hsp_lo hsp_hi u1 hu1_pc' hu1_sp
        have hu2_a0' : u2.getReg .x10 = BitVec.ofNat 64 sigIdx := by
          rw [hu2_a0, show u1.getMem (sp1 + 40#64) = s2.getMem (sp1 + 40#64) from hu1_stk 40 (by omega),
            hs2_m40, hregsP .x17 (by decide), ha7]
        obtain ⟨u3, hstW, hu3_pc, hregsW, hu3_m0, hu3_m8, hu3_bit, hu3_out⟩ :=
          writeSigNode_spec (la.save) sigIdx hsig_lt mid u2 hu2_pc hu2_a0'
            (by rw [hregsMid .x14 (by decide), hu1_14])
            (by rw [hregsMid .x15 (by decide), hu1_15])
            (by rw [hregsMid .x16 (by decide), hu1_16])
        have hu3_pc' : u3.pc = SG_PC_bgs_edge_guard + BitVec.ofNat 64 (4 * 13) := by
          rw [hu3_pc, hu2_ra]; exact bv_and_not1_of_even (by decide)
        have hregs_u13 : RegsPreserved (.x1 :: bgsEdgeGuardClob) u1 u3 :=
          hregsMid.trans hregsW (by decide) (by decide)
        have hma_u13 : MemAlignedEqOutside [(0x0060, 0x0bf8)] u1 u3 :=
          (MemAlignedEqOutside.of_all hmemMid).trans (MemAlignedEqOutside.of_writeSigNode hsig_lt hu3_out)
        have hsr_u13 : SigRegionPreserved sigIdx (sigIdx + 1) u1 u3 := by
          refine SigRegionPreserved.of_writeSigNode (nd := mid) le_rfl (by omega) hsig_lt ?_ ?_
          · intro k hk
            have hb := hu3_bit k hk
            have hu2b : u2.getByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + sigIdx / 8)) =
                u1.getByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + sigIdx / 8)) := by
              unfold MachineState.getByte; rw [hmemMid]
            rwa [hu2b] at hb
          · intro a h1 h2
            exact (hu3_out a h1 h2).trans (by unfold MachineState.getByte; rw [hmemMid])
        have hsig_u3 : SigNodeAt u3 sigIdx mid := by
          refine ⟨hu3_m0, hu3_m8, ?_⟩
          have hb := hu3_bit (sigIdx % 8) (Nat.mod_lt _ (by decide))
          have hu2b : (u2.getByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + sigIdx / 8))).getLsbD (sigIdx % 8) = false := by
            have h1 : u2.getByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + sigIdx / 8)) =
                u1.getByte (BitVec.ofNat 64 (LAYOUT_SIG + OFF_HI + sigIdx / 8)) := by
              unfold MachineState.getByte; rw [hmemMid]
            rw [h1]
            exact hsr_s_u1.preserves_sigHiZero (by omega) (fun _ _ _ => by omega) hhz sigIdx le_rfl (by omega)
          simpa [hu2b] using hb
        have hu3_sp : u3.getReg .x2 = sp1 := by rw [hregs_u13 .x2 (by decide), hu1_sp]
        have hu3_stk : ∀ off ≤ 40, off % 8 = 0 →
            u3.getMem (sp1 + BitVec.ofNat 64 off) = s2.getMem (sp1 + BitVec.ofNat 64 off) := by
          intro off hoff hoff_al
          rw [hma_u13 _
            (by rw [bv_add_small_toNat (w := sp1) (k := off) (by rw [hsp1_nat]; have := sp0.isLt; simp [MEMORY_BYTES] at hsp_hi; omega), hsp1_nat]; omega)
            (by intro r hr; simp at hr; subst hr
                rw [bv_add_small_toNat (w := sp1) (k := off) (by rw [hsp1_nat]; have := sp0.isLt; simp [MEMORY_BYTES] at hsp_hi; omega), hsp1_nat]; omega),
            hu1_stk off hoff]
        -- 4b. SavePre2 + run_chain(cap - v, v)
        obtain ⟨u4, hstSP2, hu4_pc, hu4_ra, hu4_a0, hu4_a1, hu4_a2, hu4_a3, hregsSP2, hmemSP2⟩ :=
          (begSavePre2_spec (mirror:=mirror)) sp0 hsp_al hsp_lo hsp_hi u3 hu3_pc' hu3_sp
        have hregs_u14 : RegsPreserved (.x1 :: bgsEdgeGuardClob) u1 u4 :=
          hregs_u13.trans hregsSP2 (fun _ h => h) (by decide)
        set kw := if nodeHi mid then 16 else 6
        have hMidSteps : Steps mirror u1 (8 + kw) (8 + kw) u4 :=
          Steps.of_eq ((hstMid.trans hstW).trans hstSP2) (by omega) (by omega)
        have hRC2 := WidthLiftChain.runChain_spec (la.chain) KIND_BGS_GUARD layer (bgsWord1 pos 0 owner)
          nodeIdx depth (cap - v) v mid (by decide) hl hni hd (by omega) u4 hu4_pc
          (by rw [hu4_a0, show u3.getMem (sp1 + 8#64) = s2.getMem (sp1 + 8#64) from hu3_stk 8 (by omega) rfl,
                  hs2_m8, hregsP .x10 (by decide), ha0])
          (by rw [hu4_a1, show u3.getMem (sp1 + 16#64) = s2.getMem (sp1 + 16#64) from hu3_stk 16 (by omega) rfl,
                  hs2_m16, hregsP .x11 (by decide), ha1])
          (by rw [hu4_a2,
                  show u3.getMem (sp1 + 24#64) = BitVec.ofNat 64 cap from
                    (hu3_stk 24 (by omega) rfl).trans (hs2_m24.trans ((hregsP .x12 (by decide)).trans ha2)),
                  show u3.getMem (sp1 + 32#64) = BitVec.ofNat 64 v from
                    (hu3_stk 32 (by omega) rfl).trans (hs2_m32.trans ((hregsP .x13 (by decide)).trans ha3))]
              exact bv_ofNat_sub hv_le (by omega))
          (by rw [hu4_a3, show u3.getMem (sp1 + 32#64) = s2.getMem (sp1 + 32#64) from hu3_stk 32 (by omega) rfl,
                  hs2_m32, hregsP .x13 (by decide), ha3])
          (by rw [hregsSP2 .x14 (by decide), hregsW .x14 (by decide), hregsMid .x14 (by decide), hu1_14])
          (by rw [hregsSP2 .x15 (by decide), hregsW .x15 (by decide), hregsMid .x15 (by decide), hu1_15])
          (by rw [hregsSP2 .x16 (by decide), hregsW .x16 (by decide), hregsMid .x16 (by decide), hu1_16])
        rw [chainWireM_eq_bgsGuardChainM] at hRC2
        have hRun2 := WidthLift.Mirror.steps_then hMidSteps hRC2
        -- 4c. SaveEpi + ret
        have hFinal2 := WidthLift.Mirror.then_exists
          (Q := fun w _ _ t =>
            t.pc = w.getMem sp1 &&& ~~~1#64 ∧
            t.getReg .x1 = w.getMem sp1 ∧
            t.getReg .x2 = sp0 ∧
            RegsPreserved [.x1, .x2] w t ∧
            (∀ a, t.getMem a = w.getMem a))
          (k := 3) (cyc := 3) hRun2
          (fun w _ _ ⟨_, ⟨hwpc, _, _, _, hregsRC2, _, _⟩, _, _⟩ _ => by
            have hwpc' : w.pc = SG_PC_bgs_edge_guard + BitVec.ofNat 64 (4 * 19) := by
              rw [hwpc, hu4_ra]; exact bv_and_not1_of_even (by decide)
            have hw_sp : w.getReg .x2 = sp1 := by
              rw [hregsRC2 .x2 (by decide), hregs_u14 .x2 (by decide), hu1_sp]
            exact (begSaveEpi_spec (mirror:=mirror)) sp0 hsp_al hsp_lo hsp_hi w hwpc' hw_sp)
        rw [show (do let e ← bgsGuardChainM pos layer owner depth nodeIdx (cap - v) v mid; pure (e, some mid)) =
            (fun e => (e, some mid)) <$> bgsGuardChainM pos layer owner depth nodeIdx (cap - v) v mid by
          rw [map_eq_pure_bind]]
        refine (WidthLift.Run.map (fun e => (e, some mid)) hFinal2).conseq
          (m₂ := 41 + 18 * v) (by simp [kw]; split_ifs <;> omega) ?_
        rintro t res c2 ⟨e, ⟨w, c2a, ⟨cRC2, ⟨_, hw14, hw15, hw16, hregsRC2, hmemRC2, hcRC2⟩, _, rfl⟩, _,
          ⟨htpc, htra, htsp, hregsE, hmemE⟩, rfl⟩, rfl⟩ _
        have hw_m0 : w.getMem sp1 = s.getReg .x1 := by
          rw [hmemRC2 sp1 (by intro r hr; simp [runChainMem] at hr; rw [hsp1_nat]; rcases hr with rfl | rfl <;> omega),
            hmemSP2 sp1, show u3.getMem sp1 = s2.getMem sp1 from by simpa using hu3_stk 0 (by omega) rfl,
            hs2_m0, hs1_m0]
        have hmem_u3_t : MemEqOutside runChainMem u3 t := fun a ha => by
          rw [hmemE a, hmemRC2 a ha, hmemSP2 a]
        have hsr_u3_t : SigRegionPreserved sigIdx (sigIdx + 1) u3 t :=
          SigRegionPreserved.of_memEqOutside hmem_u3_t (by
            intro r hr; simp [runChainMem] at hr; rcases hr with rfl | rfl <;> omega)
        have hsr_s_t : SigRegionPreserved sigIdx (sigIdx + 1) s t :=
          ((hsr_s_u1.mono (fun _ h1 h2 => by omega)).trans hsr_u13).trans hsr_u3_t
        have hma_s_t : MemAlignedEqOutside ((0x0060, 0x0bf8) :: bgsEdgeGuardMem sp0) s t := by
          have hm1 : MemAlignedEqOutside ((0x0060, 0x0bf8) :: bgsEdgeGuardMem sp0) s u1 :=
            (MemAlignedEqOutside.of_memEqOutside hmem_s_u1).mono_ranges (fun r hr a ha => ha r (by simp [hr]))
          have hm2 : MemAlignedEqOutside ((0x0060, 0x0bf8) :: bgsEdgeGuardMem sp0) u1 u3 :=
            hma_u13.mono_ranges (fun r hr a ha => by simp at hr; subst hr; exact ha _ (by simp))
          have hm3 : MemAlignedEqOutside ((0x0060, 0x0bf8) :: bgsEdgeGuardMem sp0) u3 t :=
            (MemAlignedEqOutside.of_memEqOutside hmem_u3_t).mono_ranges (fun r hr a ha => by
              simp [runChainMem] at hr; rcases hr with rfl | rfl
              · exact ha (0x1000, 0x1040) (by simp [bgsEdgeGuardMem])
              · exact ha (0x1200, 0x1220) (by simp [bgsEdgeGuardMem]))
          exact (hm1.trans hm2).trans hm3
        have hsig_t : SigNodeAt t sigIdx mid := by
          have hsr_e : SigRegionPreserved 0 0 u3 t :=
            SigRegionPreserved.of_memEqOutside hmem_u3_t (by
              intro r hr; simp [runChainMem] at hr; rcases hr with rfl | rfl <;> omega)
          exact hsr_e.preserves_sigNodeAt hsig_lt (by omega) hsig_u3
        refine ⟨by rw [htpc, hw_m0],
          by rw [hregsE .x14 (by decide), hw14],
          by rw [hregsE .x15 (by decide), hw15],
          by rw [hregsE .x16 (by decide), hw16],
          ?_, rfl, hsig_t, hsr_s_t, hma_s_t, ?_, ?_, ?_, ?_⟩
        · intro r hr
          by_cases hr1 : r = .x1
          · subst hr1; rw [htra, hw_m0]
          · by_cases hr2 : r = .x2
            · subst hr2; exact htsp
            · rw [hregsE r (by simp [hr1, hr2]), hregsRC2 r hr,
                hregs_u14 r (by simp [hr1, hr]), hregsRC1 r hr,
                hregs_s2 r (by simp only [List.mem_cons, List.not_mem_nil, or_false]; intro hm
                               rcases hm with rfl | rfl | rfl | rfl
                               · exact hr1 rfl
                               · exact hr2 rfl
                               · exact hr (by decide)
                               · exact hr (by decide))]
        · simp only [ExecCost.add, hcRC2, kw]; split_ifs <;> dsimp only <;> omega
        · simp only [ExecCost.add, hcRC2, kw]; split_ifs <;> dsimp only <;> omega
        · simp only [ExecCost.add, hcRC2]; split_ifs <;> dsimp only <;> omega
        · simp only [ExecCost.add, hcRC2]; split_ifs <;> dsimp only <;> omega)).conseq (m₂ := 66 + 18 * cap) (by omega) ?_
    rintro t res cost ⟨u1, mid, c1, c2, ⟨cRC1, ⟨_, _, _, _, _, _, hcRC1⟩, _, rfl⟩, _,
      ⟨htpc, ht14, ht15, ht16, hregs, hres2, hsig, hsr, hma, hc2_st, hc2_cy, hc2_bl, hc2_ca⟩, _, rfl⟩ _
    refine ⟨htpc, ht14, ht15, ht16, hregs, ⟨mid, hres2, hsig, hsr, hma⟩, ?_, ?_, ?_, ?_⟩
    · simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte, ExecCost.add, hcRC1]
      split_ifs <;> dsimp only <;> omega
    · simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte, ExecCost.add, hcRC1]
      split_ifs <;> dsimp only <;> omega
    · simp only [ExecCost.add, hcRC1, hc2_bl]; split_ifs <;> dsimp only <;> omega
    · simp only [ExecCost.add, hcRC1, hc2_ca]; split_ifs <;> dsimp only <;> omega


#print axioms bgsEdgeGuard_spec
end ShrincsGolfCandidate.Bgs4.Machine.WidthGuard
