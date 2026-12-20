-- Modified 2026-12-18 (Yukon, merge M9: kasimir47's verifier from PR 1035 (6439128f)): this file is kasimir47's PR 1035 version (verifier 2,256 code words + 1,296 data bytes = 10,320 bytes), on RKursatV's signer from PR 1037 (92501051).
-- Modified 2026-12-17. Relocate verifier startup by 70 words for the shorter fold of yukonautominer PR 1012.
-- Modified 2026-12-17. Generate the verifier fold tables directly from the 48-byte descriptor area at 0xfffaf0.
-- Adapted from Sikloon-btc PR 1008 FoldGen.sg_fold_run in DpLink and RKursatV PR 998 FoldGen.tab_run.
-- The verifier stores just the two fold descriptors and keeps its PR 996 rank packet.
import ShrincsGolfCandidate.Match.Machine.VdpSchedule
import ShrincsGolfCandidate.Match.Machine.FoldImg
import ShrincsGolfCandidate.Match.Machine.NttLoaded

namespace ShrincsGolfCandidate.S2769.Machine.FoldGen

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.S2769.Machine.Survive (DataAt paddedFoldTable bytesLE wordsLE)
open ShrincsGolfCandidate.S2769.Machine.Survive.Fold91 (row91)

set_option maxRecDepth 8000
set_option maxHeartbeats 1200000

/-- These are exactly the two tables at the front of the logical verifier data. -/
theorem vf_fold_bytes :
    FoldStream.dst = paddedFoldTable (row91 1) ++ paddedFoldTable (row91 0) := by
  have odd : (Survive.dataSections.getD 0 (0, [])).2 = paddedFoldTable (row91 1) :=
    congrArg Prod.snd (Survive.foldTable_link 1)
  have even : (Survive.dataSections.getD 1 (0, [])).2 = paddedFoldTable (row91 0) :=
    congrArg Prod.snd (Survive.foldTable_link 0)
  change (Survive.dataSections.getD 0 (0, [])).2 ++ ((Survive.dataSections.getD 1 (0, [])).2 ++ []) = _
  rw [List.append_nil, odd, even]

theorem vf_desc_odd : ∀ i < 9,
    (extractHalfword (bytesToWordLE ((VFold.payload.drop (8 * (i / 4))).take 8)) (i % 4)).toNat =
      descOdd.getD i 0 := by
  decide +kernel

theorem vf_desc_even : ∀ i < 9,
    (extractHalfword (bytesToWordLE ((VFold.payload.drop (8 * ((9 + i) / 4))).take 8)) ((9 + i) % 4)).toNat =
      descEven.getD i 0 := by
  decide +kernel

abbrev vfG1Code : List (BitVec 32) := (Vdp.foldGlueCode.drop 0).take 6
abbrev vfG2Code : List (BitVec 32) := (Vdp.foldGlueCode.drop 7).take 2
shrincs_block vfG1Block := symRun {} vfG1Code 0x2fd4#64 6
shrincs_block vfG2Block := symRun {} vfG2Code 0x2ff0#64 2

/-- The second fold generation returns directly to the verifier scratch setup.
Only the two table ranges are written. -/
theorem vf_fold_run {im : Image} (hg : CodeAt im 0x2fd4#64 Vdp.foldGlueCode)
    (hT : CodeAt im 0x32d0#64 tabCode)
    (s : MachineState) (hpc : s.pc = 0x2fd4#64) (hx2 : s.getReg .x2 = W 0xfffaf0)
    (hD : DataAt VFold.payload 0xfffaf0 s)
    (hz : ∀ k : Word, 0xff3c90 ≤ k.toNat → k.toNat < 0xff4a40 → s.getMem k = 0#64) :
    ∃ t, Steps im s 12168 17298 t ∧ t.pc = 0x2ffc#64 ∧ t.getReg .x2 = W 0xfffb14 ∧
      DataAt (paddedFoldTable (row91 1) ++ paddedFoldTable (row91 0)) 0xff3c90 t ∧
      (∀ k : Word, (k.toNat < 0xff3c90 ∨ 0xff4a40 ≤ k.toNat) → t.getMem k = s.getMem k) := by
  have hmem : MEMORY_BYTES = 2 ^ 24 := rfl
  have hlen : VFold.payload.length = 48 := VFold.payload_length
  have lenO : (tabCells 7 43 descOdd).length = 388 := by rw [tabCells_length _ _ _ (by decide)]; rfl
  have lenE : (tabCells 6 54 descEven).length = 487 := by rw [tabCells_length _ _ _ (by decide)]; rfl
  -- t5, t6, a2, a3, a0
  have hc1 : CodeAt im 0x2fd4#64 vfG1Code := CodeAt.sub hg 0 6 (by decide)
  have st1 := symRun_sound vfG1Block hc1 s hpc (by simp only [vfG1Block.res, Result.obligs, Oblig.all])
  let u1 := vfG1Block.res.toState s
  have hu1_pc : u1.pc = 0x2fec#64 := rfl
  have hu1_mem : ∀ a, u1.getMem a = s.getMem a := SymState.memEq_of_nil (st := vfG1Block.res.st) rfl s _
  have hu1_2 : u1.getReg .x2 = W 0xfffaf0 := hx2
  have hu1_10 : u1.getReg .x10 = W 0xff3c90 := rfl
  have hu1_12 : u1.getReg .x12 = W 42 := rfl
  have hu1_13 : u1.getReg .x13 = W 7 := rfl
  have hu1_30 : u1.getReg .x30 = W 32768 := rfl
  have hu1_31 : u1.getReg .x31 = W 72 := rfl
  -- jal ra, tab (odd table)
  have hf1 : fetch im u1 = some (.base (.JAL .x1 740#21)) := by
    rw [CodeAt.fetch_at hg 6 0x2e4000ef#32 rfl u1 (by rw [hu1_pc]; rfl)]; rfl
  have hj1 := BootNtt.Steps.of_jal_reg hf1
  let u2 := (u1.setReg .x1 (u1.pc + 4#64)).setPC (u1.pc + signExtend21 740#21)
  have hu2_pc : u2.pc = 0x32d0#64 := by show u1.pc + signExtend21 740#21 = _; rw [hu1_pc]; rfl
  have hu2_reg : ∀ x, x ≠ .x1 → u2.getReg x = u1.getReg x := fun x hx => by
    simp only [u2, MachineState.getReg_setPC]; exact MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hx)
  have hu2_ra : u2.getReg .x1 = 0x2ff0#64 := by
    simp only [u2, MachineState.getReg_setPC]; rw [MachineState.getReg_setReg_eq (by decide), hu1_pc]; rfl
  have hu2_mem : ∀ a, u2.getMem a = s.getMem a := fun a => hu1_mem a
  have hdescO : ∀ i < 9, (u2.getHalfword (W (0xfffaf0 + 2 * i))).toNat = descOdd.getD i 0 := by
    intro i hi
    have e0 : u2.getHalfword (W (0xfffaf0 + 2 * i)) = s.getHalfword (W (0xfffaf0 + 2 * i)) := by
      unfold MachineState.getHalfword; rw [hu2_mem]
    rw [e0, half_of_dataAt hD (by decide) (by rw [hlen]; decide) i (by rw [hlen]; omega), vf_desc_odd i hi]
  obtain ⟨u3, hr3, hu3_pc, hw3, hu3_10, hu3_2, hu3_pres⟩ :=
    tab_run hT (m := 7) (w := 43) (base := 0xff3c90) (dp := 0xfffaf0) (ds := descOdd) (by decide) (by decide)
      (by decide) rfl (by decide) (by decide) (by decide) (by decide) (by decide) u2 hu2_pc
      ((hu2_reg .x2 (by decide)).trans hu1_2) ((hu2_reg .x10 (by decide)).trans hu1_10)
      ((hu2_reg .x12 (by decide)).trans hu1_12) ((hu2_reg .x13 (by decide)).trans hu1_13)
      ((hu2_reg .x30 (by decide)).trans hu1_30) ((hu2_reg .x31 (by decide)).trans hu1_31) hdescO
  have hu3_pc' : u3.pc = 0x2ff0#64 := by rw [hu3_pc, hu2_ra]; rfl
  -- a2, a3 for the even table
  have hc2 : CodeAt im 0x2ff0#64 vfG2Code := CodeAt.sub hg 7 2 (by decide)
  have st2 := symRun_sound vfG2Block hc2 u3 hu3_pc' (by simp only [vfG2Block.res, Result.obligs, Oblig.all])
  let u4 := vfG2Block.res.toState u3
  have hu4_pc : u4.pc = 0x2ff8#64 := rfl
  have hu4_mem : ∀ a, u4.getMem a = u3.getMem a := SymState.memEq_of_nil (st := vfG2Block.res.st) rfl u3 _
  have hu4_2 : u4.getReg .x2 = W 0xfffb02 := hu3_2
  have hu4_10 : u4.getReg .x10 = W 0xff42a0 := hu3_10
  have hu4_12 : u4.getReg .x12 = W 53 := rfl
  have hu4_13 : u4.getReg .x13 = W 6 := rfl
  have hu4_30 : u4.getReg .x30 = W 32768 :=
    (hu3_pres .x30 (by decide)).trans ((hu2_reg .x30 (by decide)).trans hu1_30)
  have hu4_31 : u4.getReg .x31 = W 72 :=
    (hu3_pres .x31 (by decide)).trans ((hu2_reg .x31 (by decide)).trans hu1_31)
  -- jal ra, tab (even table)
  have hf2 : fetch im u4 = some (.base (.JAL .x1 728#21)) := by
    rw [CodeAt.fetch_at hg 9 0x2d8000ef#32 rfl u4 (by rw [hu4_pc]; rfl)]; rfl
  have hj2 := BootNtt.Steps.of_jal_reg hf2
  let u5 := (u4.setReg .x1 (u4.pc + 4#64)).setPC (u4.pc + signExtend21 728#21)
  have hu5_pc : u5.pc = 0x32d0#64 := by show u4.pc + signExtend21 728#21 = _; rw [hu4_pc]; rfl
  have hu5_reg : ∀ x, x ≠ .x1 → u5.getReg x = u4.getReg x := fun x hx => by
    simp only [u5, MachineState.getReg_setPC]; exact MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hx)
  have hu5_ra : u5.getReg .x1 = 0x2ffc#64 := by
    simp only [u5, MachineState.getReg_setPC]; rw [MachineState.getReg_setReg_eq (by decide), hu4_pc]; rfl
  have hu5_mem : ∀ a, u5.getMem a = u3.getMem a := fun a => hu4_mem a
  have hdescE : ∀ i < 9, (u5.getHalfword (W (0xfffb02 + 2 * i))).toNat = descEven.getD i 0 := by
    intro i hi
    have e0 : u5.getHalfword (W (0xfffb02 + 2 * i)) = s.getHalfword (W (0xfffaf0 + 2 * (9 + i))) := by
      rw [show 0xfffb02 + 2 * i = 0xfffaf0 + 2 * (9 + i) by omega]
      have e1 : u5.getHalfword (W (0xfffaf0 + 2 * (9 + i))) = u3.getHalfword (W (0xfffaf0 + 2 * (9 + i))) := by
        unfold MachineState.getHalfword; rw [hu5_mem]
      rw [e1, hw3.half (by omega) (by omega) (Or.inr (by rw [lenO] <;> omega))]
      unfold MachineState.getHalfword; rw [hu2_mem]
    rw [e0, half_of_dataAt hD (by decide) (by rw [hlen]; decide) (9 + i) (by rw [hlen]; omega), vf_desc_even i hi]
  obtain ⟨u6, hr6, hu6_pc, hw6, -, hu6_2, -⟩ :=
    tab_run hT (m := 6) (w := 54) (base := 0xff42a0) (dp := 0xfffb02) (ds := descEven) (by decide) (by decide)
      (by decide) rfl (by decide) (by decide) (by decide) (by decide) (by decide) u5 hu5_pc
      ((hu5_reg .x2 (by decide)).trans hu4_2) ((hu5_reg .x10 (by decide)).trans hu4_10)
      ((hu5_reg .x12 (by decide)).trans hu4_12) ((hu5_reg .x13 (by decide)).trans hu4_13)
      ((hu5_reg .x30 (by decide)).trans hu4_30) ((hu5_reg .x31 (by decide)).trans hu4_31) hdescE
  have hu6_pc' : u6.pc = 0x2ffc#64 := by rw [hu6_pc, hu5_ra]; rfl
  -- the odd table survives the even one
  have cellsO : ∀ g < (tabCells 7 43 descOdd).length,
      w32 u6 (0xff3c90 + 4 * g) = (tabCells 7 43 descOdd).getD g 0 := by
    intro g hg
    rw [lenO] at hg
    rw [hw6.out (0xff3c90 + 4 * g) (by omega) (by omega) (Or.inl (by omega)),
      w32_congr hu5_mem, hw3.cells g (by rw [lenO]; exact hg)]
  -- the even table and the zero cell after it
  have cellsE : ∀ g < (tabCells 6 54 descEven ++ [0]).length,
      w32 u6 (0xff42a0 + 4 * g) = (tabCells 6 54 descEven ++ [0]).getD g 0 := by
    intro g hg
    rw [List.length_append, lenE] at hg
    rw [List.getD_eq_getElem?_getD]
    by_cases hg' : g < 487
    · rw [List.getElem?_append_left (by rw [lenE]; exact hg'), ← List.getD_eq_getElem?_getD]
      exact hw6.cells g (by rw [lenE]; exact hg')
    · have h7 : g = 487 := by simp at hg; omega
      subst h7
      rw [List.getElem?_append_right (by rw [lenE] <;> omega), lenE]
      simp only [Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
      rw [hw6.out (0xff42a0 + 4 * 487) (by omega) (by omega) (Or.inr (by rw [lenE] <;> omega)),
        w32_congr hu5_mem,
        hw3.out (0xff42a0 + 4 * 487) (by omega) (by omega) (Or.inr (by rw [lenO] <;> omega)),
        w32_congr hu2_mem, w32_def s (by omega) (by omega),
        hz (W (0xff42a0 + 4 * 487 - (0xff42a0 + 4 * 487) % 8)) (by decide) (by decide)]
      all_goals rfl
  have dO : DataAt (paddedFoldTable (row91 1)) 0xff3c90 u6 := by
    rw [← tabWords_odd1]
    exact dataAt_of_cells cellsO (by decide) (by rw [lenO]; decide)
  have dE : DataAt (paddedFoldTable (row91 0)) 0xff42a0 u6 := by
    rw [← tabWords_even]
    exact dataAt_of_cells cellsE (by decide) (by rw [List.length_append, lenE]; decide)
  have lpO : (paddedFoldTable (row91 1)).length = 1552 := by
    rw [← tabWords_odd1, wordsLE_length', pairWords_length, lenO] <;> rfl
  refine ⟨u6, Steps.of_eq (((((st1.trans hj1).trans hr3).trans st2).trans hj2).trans hr6)
    (by decide) (by decide), hu6_pc', hu6_2,
    NttBoot.joinData dO dE (by rw [lpO]) (by rw [lpO]), ?_⟩
  intro k hk
  rw [hw6.keys k (by rw [lenE]; omega), hu5_mem, hw3.keys k (by rw [lenO]; omega), hu2_mem]

end ShrincsGolfCandidate.S2769.Machine.FoldGen
