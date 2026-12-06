import ShrincsGolfCandidate.Bgs4.Machine.UnrankWots
import ShrincsGolfCandidate.Bgs4.Machine.VerTree

/-!
# Verify `vdp` stub (stage 2): `_start` word `29` and the appended words `1223..1230` (pc `0x231c`)

Word `29` is `jal ra, vdp` (stage 1: `jal ra, bgs_extract_ranks`). `vdp` is

```
mv   s6, ra
jal  ra, ht2_init          # HT2 carry table at 0x5e000
li   a0, 0
jal  ra, wots_build_dp     # WOTS DP table, group 0 (layers 0, 1)
li   a0, 1
jal  ra, wots_build_dp     # WOTS DP table, group 1 (layers 2, 3)
mv   ra, s6
j    bgs_extract_ranks     # returns to _start word 30
```

so the three tables the stage-2 HT loop reads (`Ht2ParamsAt`, `WotsDpTableAt 0`, `WotsDpTableAt 1`) are built
once per verification, after the `H_msg` gate check and before the BGS phase.

`vdp_spec`: from word `29` with `sp = SEL_BASE` and the DP region `[0x40000, 0x5ccb0)` still zero, reach
`bgs_extract_ranks` with `ra = _start + 4·30` in `≤ VDP_STEPS = 55,627` steps / `≤ VDP_CYCLES = 63,082` cycles,
writing only `[0x40000, 0x5e200)` and `wots_build_dp`'s `48 B` frame below `sp`.
-/

namespace ShrincsGolfCandidate.Bgs4.Machine.VerDp

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.Bgs4
open ShrincsGolfCandidate.Bgs4.Machine.Rv
open ShrincsGolfCandidate.Bgs4.Machine.Images
open ShrincsGolfCandidate.Bgs4.Machine.Base
open ShrincsGolfCandidate.Bgs4.Machine.TablesAndCtrs
open ShrincsGolfCandidate.Bgs4.Machine.VerTree (verifyTopCode codeAt_verifyTop)
open ShrincsGolfCandidate.Bgs4.Machine.BgsTree (Steps.of_jal_ra_code)
open ShrincsGolfCandidate.Bgs4.Machine.UnrankWots (WotsDpTableAt WotsDpZeroed SpWotsOk wotsGrpDpBase wotsGrpEnd
  wotsBuildDpMaxSteps wotsBuildDpMaxCycles wotsBuildDp_spec wotsBuildDpClob wotsBuildDpMem wotsBuildDpCode)

set_option linter.unusedSimpArgs false

set_option maxRecDepth 100000 in
/-- `wots_build_dp` in the verify image (word `1461`). -/
theorem codeAt_wotsBuildDp_vdp : CodeAt verifyImage AutoLayout.VR_PC_wots_build_dp wotsBuildDpCode :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl

/-- Single step for `j off` (`jal x0, off`) read from a code slice. -/
private theorem vdpJ {image : Image} {base : Word} {code : List (BitVec 32)}
    (hcode : CodeAt image base code) (idx : Nat) (w : BitVec 32) (off : BitVec 21)
    (hw : code[idx]? = some w) (hdec : decodeInstruction w = some (.base (.JAL .x0 off)))
    (target : Word) (htgt : base + BitVec.ofNat 64 (4 * idx) + signExtend21 off = target)
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * idx)) :
    Steps image s 1 1 (s.setPC target) := by
  have hf : fetch image s = some (.base (.JAL .x0 off)) := by
    rw [CodeAt.fetch_at hcode idx w hw s hpc, hdec]
  have hs : ordinaryStep s (.base (.JAL .x0 off)) = some (s.setPC (s.pc + signExtend21 off)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr]; rfl
  have hst := Steps.step hf hs (Steps.refl _)
  rwa [hpc, htgt] at hst

/-- Single step for `li a0, imm` (`addi x10, x0, imm`) read from a code slice. -/
private theorem vdpLi {image : Image} {base : Word} {code : List (BitVec 32)}
    (hcode : CodeAt image base code) (idx : Nat) (w : BitVec 32) (imm : BitVec 12)
    (hw : code[idx]? = some w) (hdec : decodeInstruction w = some (.base (.ADDI .x10 .x0 imm)))
    (s : MachineState) (hpc : s.pc = base + BitVec.ofNat 64 (4 * idx)) :
    Steps image s 1 1 ((s.setReg .x10 (signExtend12 imm)).setPC (s.pc + 4#64)) := by
  have hf : fetch image s = some (.base (.ADDI .x10 .x0 imm)) := by
    rw [CodeAt.fetch_at hcode idx w hw s hpc, hdec]
  have hs : ordinaryStep s (.base (.ADDI .x10 .x0 imm)) =
      some ((s.setReg .x10 (signExtend12 imm)).setPC (s.pc + 4#64)) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, MachineState.getReg]
  exact Steps.step hf hs (Steps.refl _)

private theorem getMem_setReg_setPC (s : MachineState) (r : Reg) (v pc : Word) (a : Word) :
    ((s.setReg r v).setPC pc).getMem a = s.getMem a := by
  rw [MachineState.getMem_setPC, MachineState.getMem_setReg]

private theorem getReg_setReg_setPC_ne (s : MachineState) (r r' : Reg) (v pc : Word) (h : r ≠ r') :
    ((s.setReg r v).setPC pc).getReg r' = s.getReg r' := by
  rw [MachineState.getReg_setPC, MachineState.getReg_setReg_ne _ r r' _ h]

/-! ### The two register moves (`mv s6, ra` at `vdp + 0`, `mv ra, s6` at `vdp + 6`) -/

private def vdpBlkMv0 : List (BitVec 32) := [0x00008b13#32]
private def vdpBlkMv1 : List (BitVec 32) := [0x000b0093#32]

set_option maxRecDepth 100000 in
private theorem codeAt_vdpMv0 : CodeAt verifyImage 0x231c#64 vdpBlkMv0 :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl
set_option maxRecDepth 100000 in
private theorem codeAt_vdpMv1 : CodeAt verifyImage 0x2334#64 vdpBlkMv1 :=
  CodeAt.of_take (by decide) (by decide) (by decide) rfl

shrincs_block vdpSymMv0 := symRun {} vdpBlkMv0 0x1000#64 8
shrincs_block vdpSymMv1 := symRun {} vdpBlkMv1 0x1000#64 8

private theorem vdpIndepMv0 : allPcIndep vdpBlkMv0 = true := rfl
private theorem vdpIndepMv1 : allPcIndep vdpBlkMv1 = true := rfl
private theorem vdpPresMv0 : regFilePreserved [.x22] vdpSymMv0.res.st.regs = true := rfl
private theorem vdpPresMv1 : regFilePreserved [.x1] vdpSymMv1.res.st.regs = true := rfl
private theorem vdpMemNilMv0 : vdpSymMv0.res.st.mem = [] := rfl
private theorem vdpMemNilMv1 : vdpSymMv1.res.st.mem = [] := rfl

/-! ### `vdp_spec` -/

/-- Steps of word `29` + `vdp`: `10` glue (`jal vdp`, two `mv`, two `li`, three `jal`, the tail `j`), `ht2_init`
    (`106`) and the two `wots_build_dp` runs. -/
def VDP_STEPS : Nat := 10 + 106 + wotsBuildDpMaxSteps 0 + wotsBuildDpMaxSteps 1
/-- Cycles of word `29` + `vdp` (no hash blocks). -/
def VDP_CYCLES : Nat := 10 + 106 + wotsBuildDpMaxCycles 0 + wotsBuildDpMaxCycles 1

theorem vdp_max_eq : VDP_STEPS = 55627 ∧ VDP_CYCLES = 63082 := by decide

/-- Memory written by word `29` + `vdp` (with `sp = SEL_BASE`): the WOTS DP tables + `HT2`, and
    `wots_build_dp`'s `48 B` frame. -/
def vdpMem : List (Nat × Nat) := [(0x40000, 0x5e200), (0xffedd0, 0xffee00)]

/-- Registers word `29` + `vdp` may change (`ra` ends as `_start + 4·30`, see `vdp_spec`). -/
def vdpClob : List Reg := .x1 :: .x22 :: wotsBuildDpClob

set_option maxRecDepth 100000 in
/-- **`_start` word `29` + `vdp`**: from `pc = _start + 4·29` (`0x1074`) to `bgs_extract_ranks` with
    `ra = _start + 4·30` (`0x1078`), `HT2` and both WOTS DP tables built. -/
theorem vdp_spec (s : MachineState) (hpc : s.pc = 0x1074#64) (hsp : s.getReg .x2 = SEL_BASE)
    (hz : ∀ a : Word, 0x40000 ≤ a.toNat → a.toNat < 0x5ccb0 → s.getMem a = 0#64) :
    ∃ k c t, k ≤ VDP_STEPS ∧ c ≤ VDP_CYCLES ∧ Steps verifyImage s k c t ∧
      t.pc = AutoLayout.VR_PC_bgs_extract_ranks ∧ t.getReg .x1 = 0x1078#64 ∧
      Ht2ParamsAt t ∧ WotsDpTableAt 0 t ∧ WotsDpTableAt 1 t ∧
      RegsPreserved vdpClob s t ∧ MemEqOutside vdpMem s t := by
  have hcd := AutoLayout.codeAt_VR_vdp
  -- word 29: `jal ra, vdp`
  have hA : Steps verifyImage s 1 1 ((s.setReg .x1 0x1078#64).setPC AutoLayout.VR_PC_vdp) :=
    Steps.of_jal_ra_code codeAt_verifyTop 29 0x2a8010ef#32 _ rfl rfl _ _ rfl (by decide) s (by rw [hpc]; rfl)
  set s1 := (s.setReg .x1 0x1078#64).setPC AutoLayout.VR_PC_vdp
  have hx1_1 : s1.getReg .x1 = 0x1078#64 := by
    simp only [s1, MachineState.getReg_setPC]; rw [MachineState.getReg_setReg_eq (by decide)]
  -- vdp+0: `mv s6, ra`
  have hB : Steps verifyImage s1 1 1 _ := symRun_reloc vdpSymMv0 vdpIndepMv0 codeAt_vdpMv0 s1 rfl trivial
  set s2 := vdpSymMv0.res.st.toState s1 (vdpSymMv0.res.pc.eval s1 + (0x231c#64 - 0x1000#64)) with hs2
  have hpc2 : s2.pc = 0x2320#64 := by simp only [hs2, SymState.toState_pc, vdpSymMv0.res, E.eval]; decide
  have hregs2 : RegsPreserved [.x22] s1 s2 := SymState.regsPreserved vdpPresMv0 s1 _
  have hmem2 : ∀ a, s2.getMem a = s1.getMem a := SymState.memEq_of_nil vdpMemNilMv0 s1 _
  have hx22_2 : s2.getReg .x22 = s1.getReg .x1 := by simp [hs2, vdpSymMv0.res, RegFile.get, E.eval]
  -- vdp+1: `jal ra, ht2_init`
  have hC : Steps verifyImage s2 1 1 ((s2.setReg .x1 0x2324#64).setPC AutoLayout.VR_PC_ht2_init) :=
    Steps.of_jal_ra_code hcd 1 0x01c000ef#32 _ rfl rfl _ _ rfl (by decide) s2 (by rw [hpc2]; rfl)
  set s3 := (s2.setReg .x1 0x2324#64).setPC AutoLayout.VR_PC_ht2_init
  obtain ⟨s4, hst4, hpc4, hht4, hregs4, hmem4⟩ := ht2Init_spec codeAt_ht2Init_verify s3 rfl
  have hpc4' : s4.pc = 0x2324#64 := by
    rw [hpc4]; simp only [s3, MachineState.getReg_setPC]; rw [MachineState.getReg_setReg_eq (by decide)]; decide
  -- vdp+2: `li a0, 0`; vdp+3: `jal ra, wots_build_dp`
  have hD := vdpLi hcd 2 0x00000513#32 0#12 rfl rfl s4 (by rw [hpc4']; rfl)
  set s5 := (s4.setReg .x10 (signExtend12 0#12)).setPC (s4.pc + 4#64)
  have hpc5 : s5.pc = 0x2328#64 := by show s4.pc + 4#64 = _; rw [hpc4']; decide
  have hE : Steps verifyImage s5 1 1 ((s5.setReg .x1 0x232c#64).setPC AutoLayout.VR_PC_wots_build_dp) :=
    Steps.of_jal_ra_code hcd 3 0x3ac000ef#32 _ rfl rfl _ _ rfl (by decide) s5 (by rw [hpc5]; rfl)
  set s6 := (s5.setReg .x1 0x232c#64).setPC AutoLayout.VR_PC_wots_build_dp
  -- registers / memory bookkeeping up to `s6`
  have hsp1 : s1.getReg .x2 = SEL_BASE := by rw [getReg_setReg_setPC_ne _ _ _ _ _ (by decide)]; exact hsp
  have hsp2 : s2.getReg .x2 = SEL_BASE := by rw [hregs2 .x2 (by decide)]; exact hsp1
  have hsp4 : s4.getReg .x2 = SEL_BASE := by
    rw [hregs4 .x2 (by decide), getReg_setReg_setPC_ne _ _ _ _ _ (by decide)]; exact hsp2
  have hsp6 : s6.getReg .x2 = SEL_BASE := by
    rw [getReg_setReg_setPC_ne _ _ _ _ _ (by decide), getReg_setReg_setPC_ne _ _ _ _ _ (by decide)]; exact hsp4
  have hx10_6 : s6.getReg .x10 = BitVec.ofNat 64 0 := by
    rw [getReg_setReg_setPC_ne _ _ _ _ _ (by decide)]; simp only [s5, MachineState.getReg_setPC]
    rw [MachineState.getReg_setReg_eq (by decide)]; decide
  have hm06 : ∀ a : Word, (a.toNat < 0x5e000 ∨ 0x5e200 ≤ a.toNat) → s6.getMem a = s.getMem a := by
    intro a ha
    rw [getMem_setReg_setPC, getMem_setReg_setPC,
      hmem4 a (fun r hr => by simp [ht2InitMem] at hr; subst hr; exact ha), getMem_setReg_setPC, hmem2,
      getMem_setReg_setPC]
  have hspOk : SpWotsOk SEL_BASE := by unfold SpWotsOk; decide
  have hb0 : wotsGrpDpBase 0 = 0x40000 := rfl
  have he0 : wotsGrpEnd 0 = 0x4f060 := rfl
  have hb1 : wotsGrpDpBase 1 = 0x50000 := rfl
  have he1 : wotsGrpEnd 1 = 0x5ccb0 := rfl
  have hz6 : WotsDpZeroed 0 s6 := by
    intro a h1 h2 _
    rw [hb0] at h1; rw [he0] at h2
    rw [hm06 a (by omega)]; exact hz a (by omega) (by omega)
  obtain ⟨k0, c0, s7, hk0, hc0, hst7, hpc7, hwdp7, hregs7, hmem7⟩ :=
    wotsBuildDp_spec codeAt_wotsBuildDp_vdp 0 (by decide) s6 rfl hx10_6 (by rw [hsp6]; exact hspOk) hz6
  have hpc7' : s7.pc = 0x232c#64 := by
    rw [hpc7]; simp only [s6, MachineState.getReg_setPC]; rw [MachineState.getReg_setReg_eq (by decide)]; decide
  -- vdp+4: `li a0, 1`; vdp+5: `jal ra, wots_build_dp`
  have hF := vdpLi hcd 4 0x00100513#32 1#12 rfl rfl s7 (by rw [hpc7']; rfl)
  set s8 := (s7.setReg .x10 (signExtend12 1#12)).setPC (s7.pc + 4#64)
  have hpc8 : s8.pc = 0x2330#64 := by show s7.pc + 4#64 = _; rw [hpc7']; decide
  have hG : Steps verifyImage s8 1 1 ((s8.setReg .x1 0x2334#64).setPC AutoLayout.VR_PC_wots_build_dp) :=
    Steps.of_jal_ra_code hcd 5 0x3a4000ef#32 _ rfl rfl _ _ rfl (by decide) s8 (by rw [hpc8]; rfl)
  set s9 := (s8.setReg .x1 0x2334#64).setPC AutoLayout.VR_PC_wots_build_dp
  have hsp7 : s7.getReg .x2 = SEL_BASE := by rw [hregs7 .x2 (by decide)]; exact hsp6
  have hsp9 : s9.getReg .x2 = SEL_BASE := by
    rw [getReg_setReg_setPC_ne _ _ _ _ _ (by decide), getReg_setReg_setPC_ne _ _ _ _ _ (by decide)]; exact hsp7
  have hx10_9 : s9.getReg .x10 = BitVec.ofNat 64 1 := by
    rw [getReg_setReg_setPC_ne _ _ _ _ _ (by decide)]; simp only [s8, MachineState.getReg_setPC]
    rw [MachineState.getReg_setReg_eq (by decide)]; decide
  have hm7_9 : ∀ a, s9.getMem a = s7.getMem a := fun a => by
    rw [getMem_setReg_setPC, getMem_setReg_setPC]
  have hmem7' : ∀ a : Word, (a.toNat < 0x40000 ∨ 0x4f060 ≤ a.toNat) → (a.toNat < 0xffedd0 ∨ 0xffee00 ≤ a.toNat) →
      s7.getMem a = s6.getMem a := by
    intro a h1 h2
    apply hmem7; intro r hr
    simp only [wotsBuildDpMem, hsp6, SEL_BASE_toNat, SEL_LO, hb0, he0, List.mem_cons,
      List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact h1
    · exact h2
  have hz9 : WotsDpZeroed 1 s9 := by
    intro a h1 h2 _
    rw [hb1] at h1; rw [he1] at h2
    rw [hm7_9, hmem7' a (by omega) (by omega), hm06 a (by omega)]
    exact hz a (by omega) (by omega)
  obtain ⟨k1, c1, s10, hk1, hc1, hst10, hpc10, hwdp10, hregs10, hmem10⟩ :=
    wotsBuildDp_spec codeAt_wotsBuildDp_vdp 1 (by decide) s9 rfl hx10_9 (by rw [hsp9]; exact hspOk) hz9
  have hpc10' : s10.pc = 0x2334#64 := by
    rw [hpc10]; simp only [s9, MachineState.getReg_setPC]; rw [MachineState.getReg_setReg_eq (by decide)]; decide
  have hmem10' : ∀ a : Word, (a.toNat < 0x50000 ∨ 0x5ccb0 ≤ a.toNat) → (a.toNat < 0xffedd0 ∨ 0xffee00 ≤ a.toNat) →
      s10.getMem a = s9.getMem a := by
    intro a h1 h2
    apply hmem10; intro r hr
    simp only [wotsBuildDpMem, hsp9, SEL_BASE_toNat, SEL_LO, hb1, he1, List.mem_cons,
      List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl
    · exact h1
    · exact h2
  -- vdp+6: `mv ra, s6`
  have hH : Steps verifyImage s10 1 1 _ := symRun_reloc vdpSymMv1 vdpIndepMv1 codeAt_vdpMv1 s10 hpc10' trivial
  set s11 := vdpSymMv1.res.st.toState s10 (vdpSymMv1.res.pc.eval s10 + (0x2334#64 - 0x1000#64)) with hs11
  have hpc11 : s11.pc = 0x2338#64 := by simp only [hs11, SymState.toState_pc, vdpSymMv1.res, E.eval]; decide
  have hregs11 : RegsPreserved [.x1] s10 s11 := SymState.regsPreserved vdpPresMv1 s10 _
  have hmem11 : ∀ a, s11.getMem a = s10.getMem a := SymState.memEq_of_nil vdpMemNilMv1 s10 _
  have hx1_11 : s11.getReg .x1 = s10.getReg .x22 := by simp [hs11, vdpSymMv1.res, RegFile.get, E.eval]
  -- vdp+7: `j bgs_extract_ranks`
  have hI : Steps verifyImage s11 1 1 (s11.setPC AutoLayout.VR_PC_bgs_extract_ranks) :=
    vdpJ hcd 7 0xf34ff06f#32 _ rfl rfl _ (by decide) s11 (by rw [hpc11]; rfl)
  set t := s11.setPC AutoLayout.VR_PC_bgs_extract_ranks
  have hmt : ∀ a, t.getMem a = s11.getMem a := fun a => MachineState.getMem_setPC
  have hx22_10 : s10.getReg .x22 = 0x1078#64 := by
    rw [hregs10 .x22 (by decide), getReg_setReg_setPC_ne _ _ _ _ _ (by decide),
      getReg_setReg_setPC_ne _ _ _ _ _ (by decide), hregs7 .x22 (by decide),
      getReg_setReg_setPC_ne _ _ _ _ _ (by decide), getReg_setReg_setPC_ne _ _ _ _ _ (by decide),
      hregs4 .x22 (by decide), getReg_setReg_setPC_ne _ _ _ _ _ (by decide), hx22_2]
    exact hx1_1
  have hsteps : Steps verifyImage s (1 + 1 + 1 + 106 + 1 + 1 + k0 + 1 + 1 + k1 + 1 + 1)
      (1 + 1 + 1 + 106 + 1 + 1 + c0 + 1 + 1 + c1 + 1 + 1) t :=
    Steps.of_eq (hA.trans (hB.trans (hC.trans (hst4.trans (hD.trans (hE.trans (hst7.trans
      (hF.trans (hG.trans (hst10.trans (hH.trans hI)))))))))))
      (by omega) (by omega)
  refine ⟨_, _, t, ?_, ?_, hsteps, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold VDP_STEPS; omega
  · unfold VDP_CYCLES; omega
  · simp only [t, MachineState.getReg_setPC]; rw [hx1_11, hx22_10]
  · -- HT2: written by `ht2_init` (`s4`)
    refine Ht2ParamsAt.of_getMem hht4 fun a h1 h2 => ?_
    rw [hmt, hmem11, hmem10' a (by omega) (by omega), hm7_9, hmem7' a (by omega) (by omega),
      getMem_setReg_setPC, getMem_setReg_setPC]
  · -- WOTS DP group 0: written by the first build (`s7`)
    refine hwdp7.of_getMem_eq fun a h1 h2 => ?_
    rw [hb0] at h1; rw [he0] at h2
    rw [hmt, hmem11, hmem10' a (by omega) (by omega), hm7_9]
  · exact hwdp10.of_getMem_eq fun a _ _ => by rw [hmt, hmem11]
  · intro r hr
    have h1 : r ≠ .x1 := fun h => hr (by simp [vdpClob, h])
    have h22 : r ≠ .x22 := fun h => hr (by simp [vdpClob, h])
    have hw : r ∉ wotsBuildDpClob := fun h => hr (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h))
    have h10 : r ≠ .x10 := fun h => hw (by subst h; decide)
    have hht : r ∉ ht2InitClob := fun h => hw (by
      simp only [ht2InitClob, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl <;> decide)
    simp only [t, MachineState.getReg_setPC]
    rw [hregs11 r (by simp [h1]), hregs10 r hw, getReg_setReg_setPC_ne _ _ _ _ _ (Ne.symm h1),
      getReg_setReg_setPC_ne _ _ _ _ _ (Ne.symm h10), hregs7 r hw, getReg_setReg_setPC_ne _ _ _ _ _ (Ne.symm h1),
      getReg_setReg_setPC_ne _ _ _ _ _ (Ne.symm h10), hregs4 r hht, getReg_setReg_setPC_ne _ _ _ _ _ (Ne.symm h1),
      hregs2 r (by simp [h22]), getReg_setReg_setPC_ne _ _ _ _ _ (Ne.symm h1)]
  · intro a ha
    have h2 := ha (0x40000, 0x5e200) (by simp [vdpMem])
    have h3 := ha (0xffedd0, 0xffee00) (by simp [vdpMem])
    simp only at h2 h3
    rw [hmt, hmem11, hmem10' a (by omega) h3, hm7_9, hmem7' a (by omega) h3, hm06 a (by omega)]

end ShrincsGolfCandidate.Bgs4.Machine.VerDp
