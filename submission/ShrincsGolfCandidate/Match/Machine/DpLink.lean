-- Modified 2026-12-18 (Yukon, header call stub): the header ends with a jump to 0x1ae0, where its last three words, the pack call and the success HALT (7 words, `haltStub`) sit in unused words after the packer's stages 0..3; header 69 -> 62 words; signer 6,028 -> 6,021 words, 26,832 -> 26,804 bytes; total 44,617 bytes.
-- Modified 2026-12-18 (Yukon, one sort routine less): the search loops at 0x260c and 0x6818 call the sort routine at 0x3560 (the copy inside the selector block) instead of the copy at 0x19dc; the packer's stages 0..3 (65 words) are written over the freed words at 0x19dc and no longer end the image; the header calls 0x19dc; signer 6,093 -> 6,028 words, 27,092 -> 26,832 bytes; total 44,645 bytes.
-- Modified 2026-12-18 (Yukon, slot loop in the batch block): the packer's route slot loop and the jump to stage 4 (6 words) are written over the 6 unused runtime words at 0x1d00 after `fOpen` in the batch block; packer word 64 jumps to 0x1d00; signer 6,098 -> 6,093 words, 27,112 -> 27,092 bytes; total 44,937 bytes.
-- Modified 2026-12-18 (Yukon, stage 4 head in unused signer words): the packer's zero loop and digit pointer with a jump (9 words) are written over unused runtime words at 0x15dc after the fold table generator, and path quad 0 with a jump (4 words) over unused words at 0x1ec0; packer word 69 jumps to 0x15dc; signer 6,109 -> 6,098 words, 27,156 -> 27,112 bytes; total 44,957 bytes.
-- Modified 2026-12-18 (Yukon, packer tail in unused signer words on PR 1022): the packer leaves 85 of its words out of the image end: the final quad call and Horner group of stage 4 and stage 5 (56 words) are written over unused runtime words at 0x252c, path quads 1..5 with a jump (16 words) at 0x20b0, and path quads 6..8 with the chain loop and a jump (16 words) at 0x1c00 after the helpers; signer 6,194 -> 6,109 words, 27,496 -> 27,156 bytes; total 45,041 bytes.
-- Modified 2026-12-18 (Yukon, packer helpers in unused signer words on PR 1022): the packer's 65 helper words (unpack, pack_path_node, emit_pair, quad) leave the image end and are written over unused runtime words at 0x1afc; signer 6,259 -> 6,194 words, 27,756 -> 27,496 bytes.
-- Modified 2026-12-18 (Yukon, rank loop in dead words on PR 1021): the rank generator loop with its jump back (`genCode`, 72 words) and the 17 start-up words (`stubCode`) are written over dead runtime words at 0x1f90 and 0x24e0 (`put`, `holes`) instead of being appended; `code_at` lifts blocks outside the holes (`clear`); the entry word, the stub's jumps and the loop's exit jump are re-encoded; the signer image is 6,259 words (27,756 bytes).
-- Modified 2026-12-18 (Yukon, R1: packer route table): the entry word jumps to 17 start-up words appended after `genCode` (`stubCode`): `sp` past the route-table stream, the second pass's loop call and the third pass (LzSg), then the copy of the 148 route words from 0xff5000 to 0xfdf000 (`copy_run`, the move loop of `Survive.Release`) and the jump back to 0x51b8; the stored segment is `dataC ++ data`; `startup` also gives `RouteTabAt` and writes only [0xfdf000, 2^24).
-- Modified 2026-12-18 (Yukon, P7 = X1a + X1b on PR 1016, X1b part: fold table generator in the conversion pad): the glue calls reach the fold table generator at 0x156c (`sg_fold_run`, `startup` takes it as `tabAt`); `genCode` is 72 words; the signer image is 6,523 words; RKursatV's FoldGen.tabCode (public PR 998, submission 61aa268a) moves from the signer end (0x75ec) to 0x156c.
-- Modified 2026-12-17. Relink signer startup for the 6,451-word runtime after integrating the PR 1007 header with PR 1008.
-- Modified 2026-12-17 (Yukon, signer fold tables from PR 998's generator): the entry jump reaches the fold glue at 0x52a0 first; `FoldGen.sg_fold_run` (new): the glue and two runs of RKursatV's fold table generator (FoldGen.tabCode, public PR 998, submission 61aa268a), appended at 0x7930 (`genCode`, 100 words), write the two fold tables (3,504 bytes at 0xff3c90, `sg_fold_bytes`) from the descriptors at the start of the data, then the unpacking stage runs as before; the signer image is 6,760 words and the stored segment 2,400 bytes at 0xfff6a0; set-up +12,169 steps and +17,299 cycles for the tables.
-- Modified 2026-12-17 (Yukon, PR 996 rank generator in the PR 1006 signer): the 71 loop words of PR 996's rank generator and a jump back (`genCode`, 72 words) are appended after the last runtime word at 0x7810 (`gen_at`); the signer image is 6,732 words; the stored segment is 3,024 bytes at 0xfff430.
-- Modified 2026-12-16 by ty-perbole. Link the quad packer from Sikloon-btc PR 994 at 0x7174.
-- Modified 2026-12-16. Move the transform driver into the space recovered by sharing the conversion loop.
-- Modified 2026-12-16. Share the leaf initializers and embed the signer startup inside the vacated space.
-- Modified 2026-12-16. Share header reconstruction across 41 scanner calls and relocate the signer packer and startup by 80 words.
-- Modified 2026-12-16. Adapt prasincs PR 992 P2/P4 counted signer rows to the two-pass startup from PR 991. Keep the scan and row helpers in the boot region.
-- Modified 2026-12-16. Store three path parameters in one instruction and share their decoder.
-- Modified 2026-12-16. Combine Sikloon-btc PR 991 packed startup and verifier with zereraz PR 989 and prasincs PR 986 signer layout on PiHiker PR 984.
-- Modified 2026-12-16 by PiHiker for the shared scan and path decoder.
-- Modified 2026-12-16 by PiHiker. Share two chain call streams and relocate the signer after 0x3010.
-- Modified 2026-12-16 by PiHiker. Store the rank runs as keys to a two-byte dictionary.
-- Modified 2026-12-16 by PiHiker. Restore 1050 table words through the aligned byte-index window.
-- Modified 2026-12-16 by PiHiker. Decode the shared fold dictionary in memory.
-- Modified 2026-12-16 by PiHiker. Pack signer rounds contiguously and relink their callers.
-- Modified 2026-12-16 by PiHiker. Decode the shared fold dictionary in memory.
-- Modified 2026-12-16 (Yukon, packed data): the data segment is stored packed; the entry word jumps to an unpacking stage appended to the code, which rebuilds the old segment and continues at the first initializer.
-- Modified 2026-12-16 (Yukon, two unpack passes): the stage unpacks the 1050 table words and the rank stream separately and continues after the prefix step's slot.
import ShrincsGolfCandidate.Match.Machine.FoldRun
import ShrincsGolfCandidate.Match.Machine.DpInstall
import ShrincsGolfCandidate.Match.Machine.LzSgTab
import ShrincsGolfCandidate.Match.Machine.FoldGen

/-! # The signer's fold tables from RKursatV's table generator (Yukon, PR 1006 signer)

The glue at `0x52a0` (`DpBoot.glueCode`, reached by the entry jump) runs `FoldGen.tabCode`
(RKursatV, public PR 998, submission 61aa268a), at `0x156c` (Yukon X1b), twice: the odd table
(43 cells a row, modulus 7, descriptors `descOdd`) at `0xff3c90` and the even table (54 cells,
modulus 6, `descEven`) after it.  The 18 descriptor halfwords are the first 36 bytes of the
signer's data segment at `0xfff6a0`, read through `sp`; `sp` ends at the packed stream. -/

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

/-- The two tables are the window bytes after the first 4,896. -/
theorem sg_fold_bytes :
    Lz.natBytes 3504 Lz.sgFoldNat = paddedFoldTable (row91 1) ++ paddedFoldTable (row91 0) := by
  decide +kernel

theorem sg_desc_odd : ∀ i < 9,
    (extractHalfword (bytesToWordLE ((LzSg.data.drop (8 * (i / 4))).take 8)) (i % 4)).toNat =
      descOdd.getD i 0 := by
  decide +kernel

theorem sg_desc_even : ∀ i < 9,
    (extractHalfword (bytesToWordLE ((LzSg.data.drop (8 * ((9 + i) / 4))).take 8)) ((9 + i) % 4)).toNat =
      descEven.getD i 0 := by
  decide +kernel

abbrev sgG1Code : List (BitVec 32) := (DpBoot.glueCode.drop 0).take 6
abbrev sgG2Code : List (BitVec 32) := (DpBoot.glueCode.drop 7).take 2
shrincs_block sgG1Block := symRun {} sgG1Code 0x52a0#64 6
shrincs_block sgG2Block := symRun {} sgG2Code 0x52bc#64 2

private theorem sgJump {im : Image} {s : MachineState} {p : Word} {d : BitVec 21}
    (hf : fetch im s = some (.base (.JAL .x0 d))) (hp : s.pc + signExtend21 d = p) :
    Steps im s 1 1 (s.setPC p) := by
  have hs : ordinaryStep s (.base (.JAL .x0 d)) = some (s.setPC p) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, MachineState.setReg, hp]
  exact Steps.step hf hs (Steps.refl _)

/-- The glue and both tables: from `0x52a0` with `sp` at the data segment to `0x5368` with `sp`
after the descriptors; only `[0xff3c90, 0xff4a40)` is written. -/
theorem sg_fold_run {im : Image} (hg : CodeAt im 0x52a0#64 DpBoot.glueCode)
    (hT : CodeAt im 0x156c#64 tabCode)
    (s : MachineState) (hpc : s.pc = 0x52a0#64) (hx2 : s.getReg .x2 = W 0xfff6a0)
    (hD : DataAt LzSg.data 0xfff6a0 s)
    (hz : ∀ k : Word, 0xff3c90 ≤ k.toNat → k.toNat < 0xff4a40 → s.getMem k = 0#64) :
    ∃ t, Steps im s 12169 17299 t ∧ t.pc = 0x5368#64 ∧ t.getReg .x2 = W 0xfff6c4 ∧
      DataAt (paddedFoldTable (row91 1) ++ paddedFoldTable (row91 0)) 0xff3c90 t ∧
      (∀ k : Word, (k.toNat < 0xff3c90 ∨ 0xff4a40 ≤ k.toNat) → t.getMem k = s.getMem k) := by
  have hmem : MEMORY_BYTES = 2 ^ 24 := rfl
  have hlen : LzSg.data.length = 2400 := LzSg.data_length
  have lenO : (tabCells 7 43 descOdd).length = 388 := by rw [tabCells_length _ _ _ (by decide)]; rfl
  have lenE : (tabCells 6 54 descEven).length = 487 := by rw [tabCells_length _ _ _ (by decide)]; rfl
  -- t5, t6, a2, a3, a0
  have hc1 : CodeAt im 0x52a0#64 sgG1Code := CodeAt.sub hg 0 6 (by decide)
  have st1 := symRun_sound sgG1Block hc1 s hpc (by simp only [sgG1Block.res, Result.obligs, Oblig.all])
  let u1 := sgG1Block.res.toState s
  have hu1_pc : u1.pc = 0x52b8#64 := rfl
  have hu1_mem : ∀ a, u1.getMem a = s.getMem a := SymState.memEq_of_nil (st := sgG1Block.res.st) rfl s _
  have hu1_2 : u1.getReg .x2 = W 0xfff6a0 := hx2
  have hu1_10 : u1.getReg .x10 = W 0xff3c90 := rfl
  have hu1_12 : u1.getReg .x12 = W 42 := rfl
  have hu1_13 : u1.getReg .x13 = W 7 := rfl
  have hu1_30 : u1.getReg .x30 = W 32768 := rfl
  have hu1_31 : u1.getReg .x31 = W 72 := rfl
  -- jal ra, tab (odd table)
  have hf1 : fetch im u1 = some (.base (.JAL .x1 2081460#21)) := by
    rw [CodeAt.fetch_at hg 6 0xab4fc0ef#32 rfl u1 (by rw [hu1_pc]; rfl)]; rfl
  have hj1 := BootNtt.Steps.of_jal_reg hf1
  let u2 := (u1.setReg .x1 (u1.pc + 4#64)).setPC (u1.pc + signExtend21 2081460#21)
  have hu2_pc : u2.pc = 0x156c#64 := by show u1.pc + signExtend21 2081460#21 = _; rw [hu1_pc]; rfl
  have hu2_reg : ∀ x, x ≠ .x1 → u2.getReg x = u1.getReg x := fun x hx => by
    simp only [u2, MachineState.getReg_setPC]; exact MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hx)
  have hu2_ra : u2.getReg .x1 = 0x52bc#64 := by
    simp only [u2, MachineState.getReg_setPC]; rw [MachineState.getReg_setReg_eq (by decide), hu1_pc]; rfl
  have hu2_mem : ∀ a, u2.getMem a = s.getMem a := fun a => hu1_mem a
  have hdescO : ∀ i < 9, (u2.getHalfword (W (0xfff6a0 + 2 * i))).toNat = descOdd.getD i 0 := by
    intro i hi
    have e0 : u2.getHalfword (W (0xfff6a0 + 2 * i)) = s.getHalfword (W (0xfff6a0 + 2 * i)) := by
      unfold MachineState.getHalfword; rw [hu2_mem]
    rw [e0, half_of_dataAt hD (by decide) (by rw [hlen]; decide) i (by rw [hlen]; omega), sg_desc_odd i hi]
  obtain ⟨u3, hr3, hu3_pc, hw3, hu3_10, hu3_2, hu3_pres⟩ :=
    tab_run hT (m := 7) (w := 43) (base := 0xff3c90) (dp := 0xfff6a0) (ds := descOdd) (by decide) (by decide)
      (by decide) rfl (by decide) (by decide) (by decide) (by decide) (by decide) u2 hu2_pc
      ((hu2_reg .x2 (by decide)).trans hu1_2) ((hu2_reg .x10 (by decide)).trans hu1_10)
      ((hu2_reg .x12 (by decide)).trans hu1_12) ((hu2_reg .x13 (by decide)).trans hu1_13)
      ((hu2_reg .x30 (by decide)).trans hu1_30) ((hu2_reg .x31 (by decide)).trans hu1_31) hdescO
  have hu3_pc' : u3.pc = 0x52bc#64 := by rw [hu3_pc, hu2_ra]; rfl
  -- a2, a3 for the even table
  have hc2 : CodeAt im 0x52bc#64 sgG2Code := CodeAt.sub hg 7 2 (by decide)
  have st2 := symRun_sound sgG2Block hc2 u3 hu3_pc' (by simp only [sgG2Block.res, Result.obligs, Oblig.all])
  let u4 := sgG2Block.res.toState u3
  have hu4_pc : u4.pc = 0x52c4#64 := rfl
  have hu4_mem : ∀ a, u4.getMem a = u3.getMem a := SymState.memEq_of_nil (st := sgG2Block.res.st) rfl u3 _
  have hu4_2 : u4.getReg .x2 = W 0xfff6b2 := hu3_2
  have hu4_10 : u4.getReg .x10 = W 0xff42a0 := hu3_10
  have hu4_12 : u4.getReg .x12 = W 53 := rfl
  have hu4_13 : u4.getReg .x13 = W 6 := rfl
  have hu4_30 : u4.getReg .x30 = W 32768 :=
    (hu3_pres .x30 (by decide)).trans ((hu2_reg .x30 (by decide)).trans hu1_30)
  have hu4_31 : u4.getReg .x31 = W 72 :=
    (hu3_pres .x31 (by decide)).trans ((hu2_reg .x31 (by decide)).trans hu1_31)
  -- jal ra, tab (even table)
  have hf2 : fetch im u4 = some (.base (.JAL .x1 2081448#21)) := by
    rw [CodeAt.fetch_at hg 9 0xaa8fc0ef#32 rfl u4 (by rw [hu4_pc]; rfl)]; rfl
  have hj2 := BootNtt.Steps.of_jal_reg hf2
  let u5 := (u4.setReg .x1 (u4.pc + 4#64)).setPC (u4.pc + signExtend21 2081448#21)
  have hu5_pc : u5.pc = 0x156c#64 := by show u4.pc + signExtend21 2081448#21 = _; rw [hu4_pc]; rfl
  have hu5_reg : ∀ x, x ≠ .x1 → u5.getReg x = u4.getReg x := fun x hx => by
    simp only [u5, MachineState.getReg_setPC]; exact MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hx)
  have hu5_ra : u5.getReg .x1 = 0x52c8#64 := by
    simp only [u5, MachineState.getReg_setPC]; rw [MachineState.getReg_setReg_eq (by decide), hu4_pc]; rfl
  have hu5_mem : ∀ a, u5.getMem a = u3.getMem a := fun a => hu4_mem a
  have hdescE : ∀ i < 9, (u5.getHalfword (W (0xfff6b2 + 2 * i))).toNat = descEven.getD i 0 := by
    intro i hi
    have e0 : u5.getHalfword (W (0xfff6b2 + 2 * i)) = s.getHalfword (W (0xfff6a0 + 2 * (9 + i))) := by
      rw [show 0xfff6b2 + 2 * i = 0xfff6a0 + 2 * (9 + i) by omega]
      have e1 : u5.getHalfword (W (0xfff6a0 + 2 * (9 + i))) = u3.getHalfword (W (0xfff6a0 + 2 * (9 + i))) := by
        unfold MachineState.getHalfword; rw [hu5_mem]
      rw [e1, hw3.half (by omega) (by omega) (Or.inr (by rw [lenO] <;> omega))]
      unfold MachineState.getHalfword; rw [hu2_mem]
    rw [e0, half_of_dataAt hD (by decide) (by rw [hlen]; decide) (9 + i) (by rw [hlen]; omega), sg_desc_even i hi]
  obtain ⟨u6, hr6, hu6_pc, hw6, -, hu6_2, -⟩ :=
    tab_run hT (m := 6) (w := 54) (base := 0xff42a0) (dp := 0xfff6b2) (ds := descEven) (by decide) (by decide)
      (by decide) rfl (by decide) (by decide) (by decide) (by decide) (by decide) u5 hu5_pc
      ((hu5_reg .x2 (by decide)).trans hu4_2) ((hu5_reg .x10 (by decide)).trans hu4_10)
      ((hu5_reg .x12 (by decide)).trans hu4_12) ((hu5_reg .x13 (by decide)).trans hu4_13)
      ((hu5_reg .x30 (by decide)).trans hu4_30) ((hu5_reg .x31 (by decide)).trans hu4_31) hdescE
  have hu6_pc' : u6.pc = 0x52c8#64 := by rw [hu6_pc, hu5_ra]; rfl
  -- j 0x5368
  have hf3 : fetch im u6 = some (.base (.JAL .x0 160#21)) := by
    rw [CodeAt.fetch_at hg 10 0x0a00006f#32 rfl u6 (by rw [hu6_pc']; rfl)]; rfl
  have hj3 : Steps im u6 1 1 (u6.setPC 0x5368#64) := sgJump hf3 (by rw [hu6_pc']; rfl)
  -- memory of the end state
  have hm6 : ∀ k, (u6.setPC 0x5368#64).getMem k = u6.getMem k := fun _ => MachineState.getMem_setPC
  -- the odd table survives the even one
  have cellsO : ∀ g < (tabCells 7 43 descOdd).length,
      w32 (u6.setPC 0x5368#64) (0xff3c90 + 4 * g) = (tabCells 7 43 descOdd).getD g 0 := by
    intro g hg
    rw [lenO] at hg
    rw [w32_congr hm6, hw6.out (0xff3c90 + 4 * g) (by omega) (by omega) (Or.inl (by omega)),
      w32_congr hu5_mem, hw3.cells g (by rw [lenO]; exact hg)]
  -- the even table and the zero cell after it
  have cellsE : ∀ g < (tabCells 6 54 descEven ++ [0]).length,
      w32 (u6.setPC 0x5368#64) (0xff42a0 + 4 * g) = (tabCells 6 54 descEven ++ [0]).getD g 0 := by
    intro g hg
    rw [List.length_append, lenE] at hg
    rw [w32_congr hm6, List.getD_eq_getElem?_getD]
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
  have dO : DataAt (paddedFoldTable (row91 1)) 0xff3c90 (u6.setPC 0x5368#64) := by
    rw [← tabWords_odd1]
    exact dataAt_of_cells cellsO (by decide) (by rw [lenO]; decide)
  have dE : DataAt (paddedFoldTable (row91 0)) 0xff42a0 (u6.setPC 0x5368#64) := by
    rw [← tabWords_even]
    exact dataAt_of_cells cellsE (by decide) (by rw [List.length_append, lenE]; decide)
  have lpO : (paddedFoldTable (row91 1)).length = 1552 := by
    rw [← tabWords_odd1, wordsLE_length', pairWords_length, lenO] <;> rfl
  refine ⟨u6.setPC 0x5368#64, Steps.of_eq ((((((st1.trans hj1).trans hr3).trans st2).trans hj2).trans hr6).trans hj3)
    (by decide) (by decide), rfl, MachineState.getReg_setPC.trans hu6_2,
    NttBoot.joinData dO dE (by rw [lpO]) (by rw [lpO]), ?_⟩
  intro k hk
  rw [hm6, hw6.keys k (by rw [lenE]; omega), hu5_mem, hw3.keys k (by rw [lenO]; omega), hu2_mem]

end ShrincsGolfCandidate.S2769.Machine.FoldGen

/-! # Chain the two signer initializers and reenter the unchanged program -/

namespace ShrincsGolfCandidate.S2769.Machine.DpBoot

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open NttBoot Survive WDp

set_option maxRecDepth 8000
set_option maxHeartbeats 1400000


/-- The entry word: the jump to the start-up words at `0x24e0` (Yukon R1; in dead runtime words). -/
def entry := 0x4e00106f#32
def rear := 0xcf1ff06f#32

def embedded := synthCode ++ LzSg.stage
theorem embedded_length : embedded.length = 173 := by
  rw [embedded,List.length_append,synth_length,LzSg.stage_length]

/-- The 71 loop words of PR 996's rank generator and the jump back (at 0x20ac) to its final word at
0x52d8, written over dead runtime words at 0x1f90 (`holes`).  RKursatV's table generator sits at
0x156c in the runtime image (Yukon X1b). -/
def genCode : List (BitVec 32) := RankBoot.CwGen.sl 13 71 ++ [0x22c0306f#32]

theorem loop_len : (RankBoot.CwGen.sl 13 71).length = 71 := rfl

theorem genCode_len : genCode.length = 72 := by
  rw [genCode,List.length_append,loop_len]; rfl

/-- The packer's 65 helper words (unpack, pack_path_node, emit_pair, quad) and 16 words of its stage 4
(path quads 6..8 and the chain loop with a jump on; `packHelpers` of `RvsPack`), written over dead
runtime words at 0x1afc instead of ending the image. -/
def packTail : List (BitVec 32) :=
  [0x1655593#32, 0xf5f593#32, 0x2e58593#32, 0x1755613#32, 0x1f867613#32, 0x47860613#32, 0xc55513#32, 0x3ff57513#32,
   0x6b303#32, 0x86b383#32, 0x2068693#32, 0x2a3de33#32, 0x2a3feb3#32, 0x20e9e93#32, 0x2035293#32, 0x5eeeb3#32,
   0x2aed3b3#32, 0x2aefeb3#32, 0x20e9e93#32, 0x2031293#32, 0x202d293#32, 0x5eeeb3#32, 0x2aed2b3#32, 0x2039393#32,
   0x53e533#32, 0xbe52b3#32, 0xc70333#32, 0x533023#32, 0x58613#32, 0x4000293#32, 0x40c282b3#32, 0x5e15b3#32,
   0x55d5b3#32, 0x11512b3#32, 0x5862b3#32, 0x57b023#32, 0x878793#32, 0x155813#32, 0xfff8c293#32, 0x585833#32,
   0x2f80006f#32, 0x1863583#32, 0x7f57393#32, 0x139393#32, 0x138393#32, 0x27585b3#32, 0x1063303#32, 0x6585b3#32,
   0x755513#32, 0x7f57293#32, 0x828293#32, 0x25585b3#32, 0x863303#32, 0x6585b3#32, 0x25383b3#32, 0x755513#32,
   0xff57293#32, 0x25585b3#32, 0x63303#32, 0x6585b3#32, 0x25383b3#32, 0x855513#32, 0x2750533#32, 0xfe060613#32,
   0x1210406f#32,
   0x3e20537#32, 0xfc350513#32, 0xf99fffef#32, 0x21e20537#32, 0xfc350513#32, 0xf8dfffef#32, 0x6c15537#32, 0x98050513#32,
   0xf81fffef#32, 0x2100f13#32, 0x21e20537#32, 0xfc350513#32, 0xf71fffef#32, 0xffff0f13#32, 0xfe0f18e3#32, 0xf10006f#32]

theorem packTail_len : packTail.length = 81 := rfl

/-- The packer's tail (the last quad call and Horner group of stage 4, 3 + 28 words, and stage 5: emit
`small`, flush the final word, return, 25 words; `packTail6` of `RvsPack`), written over dead runtime
words at 0x252c instead of ending the image. Its quad, muladd and `emit_var` calls are encoded for this
address. -/
def packLast : List (BitVec 32) :=
  [0x23d3b537#32, 0xb2850513#32, 0xe6cfffef#32,
   0x3073583#32, 0x1fe00293#32, 0x25585b3#32, 0x2873283#32, 0x5585b3#32, 0x300293#32, 0x25585b3#32, 0x2073283#32,
   0x5585b3#32, 0x500293#32, 0x25585b3#32, 0x1873283#32, 0x5585b3#32, 0x800293#32, 0x25585b3#32, 0x1073283#32,
   0x5585b3#32, 0x300293#32, 0x25585b3#32, 0x873283#32, 0x5585b3#32, 0x800293#32, 0x25585b3#32, 0x73283#32,
   0x5585b3#32, 0x83ac537#32, 0xd0050513#32, 0x77903fef#32, 0x2637#32, 0x80060613#32, 0x26b7#32, 0x92068693#32,
   0x63503#32, 0x863303#32, 0x2031313#32, 0x656533#32, 0x11512b3#32, 0x5862b3#32, 0x57b023#32, 0x878793#32,
   0x155813#32, 0xfff8c293#32, 0x585833#32, 0x1060613#32, 0xfcd668e3#32, 0x63583#32, 0x863303#32, 0x2031313#32,
   0x65e5b3#32, 0x3300613#32, 0x895fffef#32, 0x107b023#32, 0x8067#32]

theorem packLast_len : packLast.length = 56 := rfl

/-- Path quads 1..5 of the packer's stage 4 with a jump on (16 words; `packQuadsA` of `RvsPack`),
written over dead runtime words at 0x20b0 right after `genCode`. Their quad calls and the jump are
encoded for this address. -/
def packMid : List (BitVec 32) :=
  [0x21c70537#32, 0xfc350513#32, 0xae9fffef#32, 0x21c28537#32, 0xfc350513#32, 0xaddfffef#32, 0x21c10537#32, 0xfc350513#32,
   0xad1fffef#32, 0x21c18537#32, 0xfc350513#32, 0xac5fffef#32, 0x21e20537#32, 0xfc350513#32, 0xab9fffef#32, 0xb15ff06f#32]

theorem packMid_len : packMid.length = 16 := rfl

/-- The zero loop and the digit pointer of the packer's stage 4 with a jump on (9 words; `packZeroCode` of
`RvsPack`), written over unused runtime words at 0x15dc after the fold table generator; the jump is
encoded for this address. -/
def packZero : List (BitVec 32) :=
  [0x22b7#32, 0x80028293#32, 0x2337#32, 0x93030313#32, 0x2b023#32, 0x828293#32, 0xfe62ece3#32, 0x57870613#32,
   0xc50006f#32]

theorem packZero_len : packZero.length = 9 := rfl

/-- Path quad 0 of the packer's stage 4 with a jump on (4 words; `packQuad0Code` of `RvsPack`), written
over unused runtime words at 0x1ec0; its quad call and the jump are encoded for this address. -/
def packQuad0 : List (BitVec 32) := [0x21e1c537#32, 0x3c350513#32, 0xcd9fffef#32, 0x1e40006f#32]

theorem packQuad0_len : packQuad0.length = 4 := rfl

/-- The route slot loop of the packer's stage 3 and the jump to stage 4 (6 words; `packSlotCode` of
`RvsPack`), written over the 6 unused runtime words at 0x1d00 after `fOpen` in the batch block; the
operand decoder call and the jump are encoded for this address. -/
def packSlot : List (BitVec 32) :=
  [0xf3503#32, 0x8f0f13#32, 0x50663#32, 0xdf1fffef#32, 0xff1ff06f#32, 0x8c9ff06f#32]

theorem packSlot_len : packSlot.length = 6 := rfl

/-- Stages 0 to 3 of the packer (65 words; `packCode` of `RvsPack`), written over the words of the sort
routine at 0x19dc that the search loops no longer call; its `emit_pair` calls and the jump to the slot loop
are encoded for this address.  The header's call stub follows at 0x1ae0 (7 words, `haltStub` of `SignTop`):
the header's last three words, the call of the packer and the success HALT. -/
def packMain : List (BitVec 32) :=
  [0x00002737#32, 0xa2070713#32, 0x05000793#32, 0x00000813#32, 0x00000893#32, 0x000012b7#32, 0x0602b503#32, 0x0682b583#32,
   0x01b00613#32, 0x18000fef#32, 0x000026b7#32, 0x00003e37#32, 0x0a0e0e13#32, 0x05070e93#32, 0x0006b503#32, 0x0086b583#32,
   0x0106b303#32, 0x0395d393#32, 0x00731313#32, 0x0063e3b3#32, 0x007eb023#32, 0x00759593#32, 0x0075d593#32, 0x03900613#32,
   0x14400fef#32, 0x02068693#32, 0x008e8e93#32, 0xfdc6e6e3#32, 0x00001eb7#32, 0x090eb503#32, 0x098eb583#32, 0x0105d313#32,
   0x02673423#32, 0x03059593#32, 0x0305d593#32, 0x01000613#32, 0x11400fef#32, 0x0a0e8e93#32, 0x040e8e13#32, 0x03070f13#32,
   0x000eb503#32, 0x008eb583#32, 0x0295d313#32, 0x006f3023#32, 0x01759593#32, 0x0175d593#32, 0x02900613#32, 0x0e800fef#32,
   0x010e8e93#32, 0x008f0f13#32, 0xfdceece3#32, 0x000012b7#32, 0x0f02b303#32, 0x1002b383#32, 0x3c033313#32, 0x00134313#32,
   0x1383b393#32, 0x0013c393#32, 0x00139393#32, 0x00736333#32, 0x12800293#32, 0x025302b3#32, 0x00fdff37#32, 0x005f0f33#32,
   0x2240006f#32,
   0x006585b3#32, 0x00b93023#32, 0x00fa0137#32, 0xef1ff0ef#32, 0x00100293#32, 0x00000513#32, 0x00000073#32]

theorem packMain_len : packMain.length = 72 := rfl

/-- Yukon R1, at 0x24e0: `sp += 320` (past the route-table stream) and the jump to the
fold glue at 0x52a0. -/
def stub0Code : List (BitVec 32) := [0x14010113#32, 0x5bd0206f#32]
/-- At 0x2500 (after the third pass): `a1 = 0xfdf000`, `a0 = 0xff5000`, `a2 = a0 + 1184`. -/
def copyHead : List (BitVec 32) := [0x00fdf5b7#32, 0x00ff5537#32, 0x4a050613#32]
/-- At 0x2520: the jump back to the table cursor words at 0x51b8. -/
def backCode : List (BitVec 32) := [0x4990206f#32]

/-! Yukon R1: the start-up copy of the route table (the move loop of `Survive.Release`, copied here
because the start-up proofs come before it in the import order). -/

section CopyLoop
open ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

variable {im : Image} {pc : Word} {s t : MachineState} {a b n : Nat}

private abbrev cw (n : Nat) : Word := BitVec.ofNat 64 n
private def ccell (s : MachineState) (a : Nat) : Word := s.getMem (BitVec.ofNat 64 a)

/-- `ld x5,0(x10); sd x5,0(x11); addi x10,x10,8; addi x11,x11,8; bne x10,x12,-16`. -/
def routeCopyCode : List (BitVec 32) :=
  [0x00053283#32,0x0055b023#32,0x00850513#32,0x00858593#32,0xfec518e3#32]
shrincs_block routeCopyBlock := symRun {} routeCopyCode 0x1000#64 5
abbrev routeCopyCl := [Reg.x5,.x10,.x11]

theorem routeCopy_turn (hc : CodeAt im pc routeCopyCode) (hp : s.pc = pc)
    (x : s.getReg .x10 = cw a) (y : s.getReg .x11 = cw b)
    {d : Nat} (z : s.getReg .x12 = cw d) (aa : a%8 = 0) (ba : b%8 = 0)
    (len : a+8 ≤ d) (lo : d ≤ MEMORY_BYTES) (hi : b+8 ≤ MEMORY_BYTES) :
    ∃ t, Steps im s 5 5 t ∧ t.pc = (if a+8 = d then pc+20 else pc) ∧
      t.getReg .x10 = cw (a+8) ∧ t.getReg .x11 = cw (b+8) ∧ ccell t b = ccell s a ∧
      RegsPreserved routeCopyCl s t ∧ MemEqOutside [(b,b+8)] s t := by
  have bound : MEMORY_BYTES = 2^24 := rfl
  have e : s.getReg .x10 + 8#64 = cw (a+8) := by rw [x]; exact bv_ofNat_add _ 8
  have f : s.getReg .x11 + 8#64 = cw (b+8) := by rw [y]; exact bv_ofNat_add _ 8
  refine ⟨_,symRun_reloc routeCopyBlock rfl hc s hp ?_,?_,e,f,?_,SymState.regsPreserved rfl s _,?_⟩
  · simp only [Result.obligs,routeCopyBlock.res,Oblig.all,Oblig.holds,Addr.eval,E.eval,x,y,
      BitVec.add_zero]
    constructor <;> apply accessValid_of_nat <;>
      rw [bv_ofNat_toNat_of_lt (by omega)] <;> omega
  · have eq : cw (a+8) = cw d ↔ a+8 = d := by
      rw [← BitVec.toNat_inj,cw,cw,bv_ofNat_toNat_of_lt (by omega),bv_ofNat_toNat_of_lt (by omega)]
    simp only [SymState.toState_pc,routeCopyBlock.res,E.eval,BinOp.eval,CmpOp.eval,e,z,bne_iff_ne,ne_eq,eq]
    by_cases h : a+8 = d
    · rw [if_neg (by simp [h]),if_pos h]; exact bv_reloc_pc0 pc 20
    · rw [if_pos h,if_neg h]; simp
  · simp [ccell,SymState.toState_getMem,routeCopyBlock.res,memEval,Addr.eval,E.eval,x,y,cw]
  · intro p out
    rw [SymState.toState_getMem,memEval_eq_of_ne]
    intro kv he
    simp only [routeCopyBlock.res,List.mem_singleton] at he
    subst kv
    simp only [Addr.eval,E.eval,y,BitVec.add_zero]
    rintro rfl
    simp only [List.forall_mem_singleton,cw,bv_ofNat_toNat_of_lt (by omega : b < 2^64)] at out
    omega

def RouteCopied (s t : MachineState) (a b n : Nat) : Prop :=
  ∀ k < n, ccell t (b+8*k) = ccell s (a+8*k)

theorem routeCopy_run (hc : CodeAt im pc routeCopyCode) (hp : s.pc = pc) (len : 0 < n)
    (x : s.getReg .x10 = cw a) (y : s.getReg .x11 = cw b)
    (z : s.getReg .x12 = cw (a+8*n)) (aa : a%8 = 0) (ba : b%8 = 0)
    (sep : a+8*n ≤ b ∨ b+8*n ≤ a) (lo : a+8*n ≤ MEMORY_BYTES) (hi : b+8*n ≤ MEMORY_BYTES) :
    ∃ t, Steps im s (5*n) (5*n) t ∧ t.pc = pc+20 ∧
      RegsPreserved routeCopyCl s t ∧ MemEqOutside [(b,b+8*n)] s t ∧ RouteCopied s t a b n := by
  induction n generalizing a b s with
  | zero => omega
  | succ n ih =>
    obtain ⟨u,su,pos,src,dst,get,reg,mem⟩ := routeCopy_turn hc hp x y z aa ba (by omega) lo (by omega)
    by_cases h : n = 0
    · subst n
      rw [if_pos (by omega)] at pos
      refine ⟨_,su,pos,reg,mem,fun k hk => ?_⟩
      obtain rfl : k = 0 := by omega
      exact get
    rw [if_neg (by omega)] at pos
    obtain ⟨v,uv,pv,rv,mv,cp⟩ := ih pos (by omega) src dst
      (by rw [reg _ (by decide),z]; congr 1; omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    rw [show 5*(n+1) = 5+5*n by omega]
    refine ⟨_,su.trans uv,pv,reg.trans rv (by decide) (by decide),?_,?_⟩
    · intro p out
      simp only [List.forall_mem_singleton] at out
      rw [mv p (by simp; omega),mem p (by simp; omega)]
    · unfold MEMORY_BYTES at hi lo
      rintro (_|k) hk
      · exact (mv (cw b) (by simp only [List.forall_mem_singleton,cw,bv_ofNat_toNat_of_lt (by omega : b < 2^64)]; omega)).trans get
      · rw [show b + 8*(k+1) = b+8+8*k by omega,show a + 8*(k+1) = a+8+8*k by omega,cp k (by omega)]
        apply mem
        rw [bv_ofNat_toNat_of_lt (by omega)]
        simp; omega

end CopyLoop

/-- The start-up words (Yukon R1): 17 words, written over dead runtime words at 0x24e0. -/
def stubCode : List (BitVec 32) :=
  stub0Code ++ LzSg.passBCode ++ LzSg.passCCode ++ copyHead ++ routeCopyCode ++ backCode

theorem stubCode_len : stubCode.length = 17 := rfl

/-- Overwrite the words of `l` from index `i` with `vs`; the length is kept when they fit. -/
def put {α : Type} (l : List α) (i : Nat) (vs : List α) : List α := l.take i ++ (vs ++ l.drop (i + vs.length))

theorem put_get {α : Type} {l vs : List α} {i k : Nat} (hd : k < i ∨ i + vs.length ≤ k) (hk : k < l.length) :
    (put l i vs)[k]? = l[k]? := by
  unfold put
  rcases hd with hd | hd
  · rw [List.getElem?_append_left (by simp <;> omega)]
    simp [hd]
  · rw [List.getElem?_append_right (by simp <;> omega), List.getElem?_append_right (by simp <;> omega)]
    simp [List.getElem?_drop]
    congr 1; omega

/-- A block outside the overwritten words survives. -/
theorem put_prefix {α : Type} {l ws vs : List α} {i j : Nat} (h : ws <+: l.drop j)
    (hd : j + ws.length ≤ i ∨ i + vs.length ≤ j) : ws <+: (put l i vs).drop j := by
  rw [List.prefix_iff_eq_take] at h ⊢
  have hl : ws.length ≤ l.length - j := by
    have := congrArg List.length h; simp at this; omega
  rw [h]
  apply List.ext_getElem?
  intro k
  simp only [List.getElem?_take, List.getElem?_drop, List.length_take, List.length_drop]
  by_cases hk : k < min ws.length (l.length - j)
  · have hk' : k < ws.length := by omega
    simp only [hk, hk', if_true]
    rw [put_get (by omega) (by omega)]
  · simp only [hk, if_false]
    rw [if_neg (by omega)]

theorem put_at {α : Type} {l vs : List α} {i : Nat} (hi : i ≤ l.length) : vs <+: (put l i vs).drop i := by
  unfold put
  rw [List.drop_append_of_le_length (by simp <;> omega), List.drop_eq_nil_of_le (by simp <;> omega), List.nil_append]
  exact List.prefix_append _ _

theorem put_length {α : Type} {l vs : List α} {i : Nat} (hi : i + vs.length ≤ l.length) :
    (put l i vs).length = l.length := by
  unfold put; simp; omega

/-- Dead runtime words reused for the start-up code: `[0x1f90, 0x20b0)` (part of the unreachable
batch lookup/fresh code of `Sr.UO.signPost`) takes `genCode`, `[0x24e0, 0x2524)` (part of the
unreachable `Left.driver`/`Left.markCode`) takes `stubCode`, `[0x1afc, 0x1c00)` (65 of the
83 unused words below the batch slot at 0x1c48) takes the packer helpers `packTail`, and
`[0x252c, 0x260c)` (the top 56 unused words of that unreachable block) takes the packer's
tail `packLast`.  The packer's stage 4 head takes `[0x15dc, 0x1600)` (`packZero`, in the unused words
after the fold table generator) and `[0x1ec0, 0x1ed0)` (`packQuad0`); its slot loop takes
`[0x1d00, 0x1d18)` (`packSlot`, the words after `fOpen` in the batch block); its stages 0 to 3 take
`[0x19dc, 0x1afc)` (`packMain`, the 72 words of the sort routine the search loops no longer call, with the
header's call stub). -/
def holes : List (Nat × Nat) :=
  [(0x15dc, 0x1600), (0x19dc, 0x1afc), (0x1afc, 0x1c40), (0x1d00, 0x1d18), (0x1ec0, 0x1ed0), (0x1f90, 0x20f0),
   (0x24e0, 0x2524), (0x252c, 0x260c)]

/-- A block of `n` words at `a` lies after the entry word and outside both holes. -/
def clear (a n : Nat) : Bool :=
  decide (0x1004 ≤ a) && holes.all fun h => decide (a + 4 * n ≤ h.1) || decide (h.2 ≤ a)

/-- The runtime with its entry word replaced and the start-up code written over dead words;
nothing is appended. -/
def program (im : Image) (_pre : List Byte) : Image :=
  ⟨entry :: put (put (put (put (put (put (put (put (put (im.code.drop 1) 702 packTail) 995 genCode) 1335 stubCode) 1354 packLast) 1067 packMid) 374 packZero) 943 packQuad0) 831 packSlot) 630 packMain,LzSg.dataC ++ LzSg.data⟩

variable {im : Image} {pre : List Byte}

theorem code_at {p : Word} {ws : List (BitVec 32)}
    (hc : CodeAt im p ws) (lo : clear p.toNat ws.length = true) : CodeAt (program im pre) p ws := by
  obtain ⟨l,al,last,pref⟩ := hc
  refine ⟨l,al,last,?_⟩
  simp [clear,holes] at lo
  let j := (p.toNat-0x1000)/4
  have e : (p.toNat-0x1000)/4 = (j-1)+1 := by unfold j; omega
  change ws <+: (entry :: put (put (put (put (put (put (put (put (put (im.code.drop 1) 702 packTail) 995 genCode) 1335 stubCode) 1354 packLast) 1067 packMid) 374 packZero) 943 packQuad0) 831 packSlot) 630 packMain).drop _
  rw [e,List.drop_succ_cons]
  have pref' : ws <+: (im.code.drop 1).drop (j-1) := by
    rw [List.drop_drop,show 1+(j-1) = (p.toNat-0x1000)/4 by unfold j; omega]; exact pref
  refine put_prefix (put_prefix (put_prefix (put_prefix (put_prefix (put_prefix (put_prefix (put_prefix (put_prefix pref' ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_
  · rw [packTail_len]; unfold j; omega
  · rw [genCode_len]; unfold j; omega
  · rw [stubCode_len]; unfold j; omega
  · rw [packLast_len]; unfold j; omega
  · rw [packMid_len]; unfold j; omega
  · rw [packZero_len]; unfold j; omega
  · rw [packQuad0_len]; unfold j; omega
  · rw [packSlot_len]; unfold j; omega
  · rw [packMain_len]; unfold j; omega

/-- Every block from 0x260c on lies above all holes. -/
theorem clear_of_ge {a : Nat} (n : Nat) (h : 0x260c ≤ a) : clear a n = true := by
  simp [clear,holes]; omega

theorem program_length (len : im.code.length = 6021) :
    (program im pre).code.length = 6021 := by
  have l0 : (im.code.drop 1).length = 6020 := by rw [List.length_drop,len]
  have l1 : (put (im.code.drop 1) 702 packTail).length = 6020 := by
    rw [put_length (by rw [l0,packTail_len]; decide),l0]
  have l2 : (put (put (im.code.drop 1) 702 packTail) 995 genCode).length = 6020 := by
    rw [put_length (by rw [l1,genCode_len]; decide),l1]
  have l3 : (put (put (put (im.code.drop 1) 702 packTail) 995 genCode) 1335 stubCode).length = 6020 := by
    rw [put_length (by rw [l2,stubCode_len]; decide),l2]
  show (entry :: put (put (put (put (put (put (put (put (put (im.code.drop 1) 702 packTail) 995 genCode) 1335 stubCode) 1354 packLast) 1067 packMid) 374 packZero) 943 packQuad0) 831 packSlot) 630 packMain).length = 6021
  have l4 : (put (put (put (put (im.code.drop 1) 702 packTail) 995 genCode) 1335 stubCode) 1354 packLast).length = 6020 := by
    rw [put_length (by rw [l3,packLast_len]; decide),l3]
  have l5 : (put (put (put (put (put (im.code.drop 1) 702 packTail) 995 genCode) 1335 stubCode) 1354 packLast) 1067 packMid).length = 6020 := by
    rw [put_length (by rw [l4,packMid_len]; decide),l4]
  have l6 : (put (put (put (put (put (put (im.code.drop 1) 702 packTail) 995 genCode) 1335 stubCode) 1354 packLast) 1067 packMid) 374 packZero).length = 6020 := by
    rw [put_length (by rw [l5,packZero_len]; decide),l5]
  have l7 : (put (put (put (put (put (put (put (im.code.drop 1) 702 packTail) 995 genCode) 1335 stubCode) 1354 packLast) 1067 packMid) 374 packZero) 943 packQuad0).length = 6020 := by
    rw [put_length (by rw [l6,packQuad0_len]; decide),l6]
  have l8 : (put (put (put (put (put (put (put (put (im.code.drop 1) 702 packTail) 995 genCode) 1335 stubCode) 1354 packLast) 1067 packMid) 374 packZero) 943 packQuad0) 831 packSlot).length = 6020 := by
    rw [put_length (by rw [l7,packSlot_len]; decide),l7]
  rw [List.length_cons,put_length (by rw [l8,packMain_len]; decide),l8]

theorem pack_at (len : im.code.length = 6021) : CodeAt (program im pre) 0x1afc packTail := by
  have l0 : (im.code.drop 1).length = 6020 := by rw [List.length_drop,len]
  refine ⟨by decide,by decide,by rw [packTail_len]; decide,?_⟩
  change packTail <+: (entry :: put (put (put (put (put (put (put (put (put (im.code.drop 1) 702 packTail) 995 genCode) 1335 stubCode) 1354 packLast) 1067 packMid) 374 packZero) 943 packQuad0) 831 packSlot) 630 packMain).drop (702+1)
  rw [List.drop_succ_cons]
  refine put_prefix ?_ (by rw [packTail_len]; decide)
  refine put_prefix ?_ (by rw [packTail_len]; decide)
  exact put_prefix (put_prefix (put_prefix (put_prefix (put_prefix (put_prefix (put_at (by rw [l0]; decide))
    (by rw [packTail_len]; decide)) (by rw [packTail_len]; decide)) (by rw [packTail_len]; decide))
    (by rw [packTail_len]; decide)) (by rw [packTail_len]; decide)) (by rw [packTail_len]; decide)

theorem gen_at (len : im.code.length = 6021) : CodeAt (program im pre) 0x1f90 genCode := by
  have l0 : (im.code.drop 1).length = 6020 := by rw [List.length_drop,len]
  have l1 : (put (im.code.drop 1) 702 packTail).length = 6020 := by
    rw [put_length (by rw [l0,packTail_len]; decide),l0]
  refine ⟨by decide,by decide,by rw [genCode_len]; decide,?_⟩
  change genCode <+: (entry :: put (put (put (put (put (put (put (put (put (im.code.drop 1) 702 packTail) 995 genCode) 1335 stubCode) 1354 packLast) 1067 packMid) 374 packZero) 943 packQuad0) 831 packSlot) 630 packMain).drop (995+1)
  rw [List.drop_succ_cons]
  refine put_prefix ?_ (by rw [genCode_len]; decide)
  refine put_prefix ?_ (by rw [genCode_len]; decide)
  exact put_prefix (put_prefix (put_prefix (put_prefix (put_prefix (put_at (by rw [l1]; decide))
    (by rw [genCode_len]; decide)) (by rw [genCode_len]; decide)) (by rw [genCode_len]; decide))
    (by rw [genCode_len]; decide)) (by rw [genCode_len]; decide)

theorem stub_at (len : im.code.length = 6021) : CodeAt (program im pre) 0x24e0 stubCode := by
  have l0 : (im.code.drop 1).length = 6020 := by rw [List.length_drop,len]
  have l1 : (put (im.code.drop 1) 702 packTail).length = 6020 := by
    rw [put_length (by rw [l0,packTail_len]; decide),l0]
  have l2 : (put (put (im.code.drop 1) 702 packTail) 995 genCode).length = 6020 := by
    rw [put_length (by rw [l1,genCode_len]; decide),l1]
  refine ⟨by decide,by decide,by rw [stubCode_len]; decide,?_⟩
  change stubCode <+: (entry :: put (put (put (put (put (put (put (put (put (im.code.drop 1) 702 packTail) 995 genCode) 1335 stubCode) 1354 packLast) 1067 packMid) 374 packZero) 943 packQuad0) 831 packSlot) 630 packMain).drop (1335+1)
  rw [List.drop_succ_cons]
  refine put_prefix ?_ (by rw [stubCode_len]; decide)
  refine put_prefix ?_ (by rw [stubCode_len]; decide)
  exact put_prefix (put_prefix (put_prefix (put_prefix (put_at (by rw [l2]; decide)) (by rw [stubCode_len]; decide))
    (by rw [stubCode_len]; decide)) (by rw [stubCode_len]; decide)) (by rw [stubCode_len]; decide)

theorem last_at (len : im.code.length = 6021) : CodeAt (program im pre) 0x252c packLast := by
  have l0 : (im.code.drop 1).length = 6020 := by rw [List.length_drop,len]
  have l1 : (put (im.code.drop 1) 702 packTail).length = 6020 := by
    rw [put_length (by rw [l0,packTail_len]; decide),l0]
  have l2 : (put (put (im.code.drop 1) 702 packTail) 995 genCode).length = 6020 := by
    rw [put_length (by rw [l1,genCode_len]; decide),l1]
  have l3 : (put (put (put (im.code.drop 1) 702 packTail) 995 genCode) 1335 stubCode).length = 6020 := by
    rw [put_length (by rw [l2,stubCode_len]; decide),l2]
  refine ⟨by decide,by decide,by rw [packLast_len]; decide,?_⟩
  change packLast <+: (entry :: put (put (put (put (put (put (put (put (put (im.code.drop 1) 702 packTail) 995 genCode) 1335 stubCode) 1354 packLast) 1067 packMid) 374 packZero) 943 packQuad0) 831 packSlot) 630 packMain).drop (1354+1)
  rw [List.drop_succ_cons]
  refine put_prefix ?_ (by rw [packLast_len]; decide)
  refine put_prefix ?_ (by rw [packLast_len]; decide)
  exact put_prefix (put_prefix (put_prefix (put_at (by rw [l3]; decide)) (by rw [packLast_len]; decide))
    (by rw [packLast_len]; decide)) (by rw [packLast_len]; decide)

theorem mid_at (len : im.code.length = 6021) : CodeAt (program im pre) 0x20b0 packMid := by
  have l0 : (im.code.drop 1).length = 6020 := by rw [List.length_drop,len]
  have l1 : (put (im.code.drop 1) 702 packTail).length = 6020 := by
    rw [put_length (by rw [l0,packTail_len]; decide),l0]
  have l2 : (put (put (im.code.drop 1) 702 packTail) 995 genCode).length = 6020 := by
    rw [put_length (by rw [l1,genCode_len]; decide),l1]
  have l3 : (put (put (put (im.code.drop 1) 702 packTail) 995 genCode) 1335 stubCode).length = 6020 := by
    rw [put_length (by rw [l2,stubCode_len]; decide),l2]
  have l4 : (put (put (put (put (im.code.drop 1) 702 packTail) 995 genCode) 1335 stubCode) 1354 packLast).length = 6020 := by
    rw [put_length (by rw [l3,packLast_len]; decide),l3]
  refine ⟨by decide,by decide,by rw [packMid_len]; decide,?_⟩
  change packMid <+: (entry :: put (put (put (put (put (put (put (put (put (im.code.drop 1) 702 packTail) 995 genCode) 1335 stubCode) 1354 packLast) 1067 packMid) 374 packZero) 943 packQuad0) 831 packSlot) 630 packMain).drop (1067+1)
  rw [List.drop_succ_cons]
  refine put_prefix ?_ (by rw [packMid_len]; decide)
  refine put_prefix ?_ (by rw [packMid_len]; decide)
  exact put_prefix (put_prefix (put_at (by rw [l4]; decide)) (by rw [packMid_len]; decide))
    (by rw [packMid_len]; decide)

theorem zero_at (len : im.code.length = 6021) : CodeAt (program im pre) 0x15dc packZero := by
  have l0 : (im.code.drop 1).length = 6020 := by rw [List.length_drop,len]
  have l1 : (put (im.code.drop 1) 702 packTail).length = 6020 := by
    rw [put_length (by rw [l0,packTail_len]; decide),l0]
  have l2 : (put (put (im.code.drop 1) 702 packTail) 995 genCode).length = 6020 := by
    rw [put_length (by rw [l1,genCode_len]; decide),l1]
  have l3 : (put (put (put (im.code.drop 1) 702 packTail) 995 genCode) 1335 stubCode).length = 6020 := by
    rw [put_length (by rw [l2,stubCode_len]; decide),l2]
  have l4 : (put (put (put (put (im.code.drop 1) 702 packTail) 995 genCode) 1335 stubCode) 1354 packLast).length = 6020 := by
    rw [put_length (by rw [l3,packLast_len]; decide),l3]
  have l5 : (put (put (put (put (put (im.code.drop 1) 702 packTail) 995 genCode) 1335 stubCode) 1354 packLast) 1067 packMid).length = 6020 := by
    rw [put_length (by rw [l4,packMid_len]; decide),l4]
  refine ⟨by decide,by decide,by rw [packZero_len]; decide,?_⟩
  change packZero <+: (entry :: put (put (put (put (put (put (put (put (put (im.code.drop 1) 702 packTail) 995 genCode) 1335 stubCode) 1354 packLast) 1067 packMid) 374 packZero) 943 packQuad0) 831 packSlot) 630 packMain).drop (374+1)
  rw [List.drop_succ_cons]
  refine put_prefix ?_ (by rw [packZero_len]; decide)
  refine put_prefix ?_ (by rw [packZero_len]; decide)
  exact put_prefix (put_at (by rw [l5]; decide)) (by rw [packZero_len]; decide)

theorem quad0_at (len : im.code.length = 6021) : CodeAt (program im pre) 0x1ec0 packQuad0 := by
  have l0 : (im.code.drop 1).length = 6020 := by rw [List.length_drop,len]
  have l1 : (put (im.code.drop 1) 702 packTail).length = 6020 := by
    rw [put_length (by rw [l0,packTail_len]; decide),l0]
  have l2 : (put (put (im.code.drop 1) 702 packTail) 995 genCode).length = 6020 := by
    rw [put_length (by rw [l1,genCode_len]; decide),l1]
  have l3 : (put (put (put (im.code.drop 1) 702 packTail) 995 genCode) 1335 stubCode).length = 6020 := by
    rw [put_length (by rw [l2,stubCode_len]; decide),l2]
  have l4 : (put (put (put (put (im.code.drop 1) 702 packTail) 995 genCode) 1335 stubCode) 1354 packLast).length = 6020 := by
    rw [put_length (by rw [l3,packLast_len]; decide),l3]
  have l5 : (put (put (put (put (put (im.code.drop 1) 702 packTail) 995 genCode) 1335 stubCode) 1354 packLast) 1067 packMid).length = 6020 := by
    rw [put_length (by rw [l4,packMid_len]; decide),l4]
  have l6 : (put (put (put (put (put (put (im.code.drop 1) 702 packTail) 995 genCode) 1335 stubCode) 1354 packLast) 1067 packMid) 374 packZero).length = 6020 := by
    rw [put_length (by rw [l5,packZero_len]; decide),l5]
  refine ⟨by decide,by decide,by rw [packQuad0_len]; decide,?_⟩
  change packQuad0 <+: (entry :: put (put (put (put (put (put (put (put (put (im.code.drop 1) 702 packTail) 995 genCode) 1335 stubCode) 1354 packLast) 1067 packMid) 374 packZero) 943 packQuad0) 831 packSlot) 630 packMain).drop (943+1)
  rw [List.drop_succ_cons]
  refine put_prefix ?_ (by rw [packQuad0_len]; decide)
  refine put_prefix ?_ (by rw [packQuad0_len]; decide)
  exact put_at (by rw [l6]; decide)

theorem slot_at (len : im.code.length = 6021) : CodeAt (program im pre) 0x1d00 packSlot := by
  have l0 : (im.code.drop 1).length = 6020 := by rw [List.length_drop,len]
  have l1 : (put (im.code.drop 1) 702 packTail).length = 6020 := by
    rw [put_length (by rw [l0,packTail_len]; decide),l0]
  have l2 : (put (put (im.code.drop 1) 702 packTail) 995 genCode).length = 6020 := by
    rw [put_length (by rw [l1,genCode_len]; decide),l1]
  have l3 : (put (put (put (im.code.drop 1) 702 packTail) 995 genCode) 1335 stubCode).length = 6020 := by
    rw [put_length (by rw [l2,stubCode_len]; decide),l2]
  have l4 : (put (put (put (put (im.code.drop 1) 702 packTail) 995 genCode) 1335 stubCode) 1354 packLast).length = 6020 := by
    rw [put_length (by rw [l3,packLast_len]; decide),l3]
  have l5 : (put (put (put (put (put (im.code.drop 1) 702 packTail) 995 genCode) 1335 stubCode) 1354 packLast) 1067 packMid).length = 6020 := by
    rw [put_length (by rw [l4,packMid_len]; decide),l4]
  have l6 : (put (put (put (put (put (put (im.code.drop 1) 702 packTail) 995 genCode) 1335 stubCode) 1354 packLast) 1067 packMid) 374 packZero).length = 6020 := by
    rw [put_length (by rw [l5,packZero_len]; decide),l5]
  have l7 : (put (put (put (put (put (put (put (im.code.drop 1) 702 packTail) 995 genCode) 1335 stubCode) 1354 packLast) 1067 packMid) 374 packZero) 943 packQuad0).length = 6020 := by
    rw [put_length (by rw [l6,packQuad0_len]; decide),l6]
  refine ⟨by decide,by decide,by rw [packSlot_len]; decide,?_⟩
  change packSlot <+: (entry :: put (put (put (put (put (put (put (put (put (im.code.drop 1) 702 packTail) 995 genCode) 1335 stubCode) 1354 packLast) 1067 packMid) 374 packZero) 943 packQuad0) 831 packSlot) 630 packMain).drop (831+1)
  rw [List.drop_succ_cons]
  refine put_prefix ?_ (by rw [packSlot_len]; decide)
  exact put_at (by rw [l7]; decide)

theorem main_at (len : im.code.length = 6021) : CodeAt (program im pre) 0x19dc packMain := by
  have l0 : (im.code.drop 1).length = 6020 := by rw [List.length_drop,len]
  have l1 : (put (im.code.drop 1) 702 packTail).length = 6020 := by
    rw [put_length (by rw [l0,packTail_len]; decide),l0]
  have l2 : (put (put (im.code.drop 1) 702 packTail) 995 genCode).length = 6020 := by
    rw [put_length (by rw [l1,genCode_len]; decide),l1]
  have l3 : (put (put (put (im.code.drop 1) 702 packTail) 995 genCode) 1335 stubCode).length = 6020 := by
    rw [put_length (by rw [l2,stubCode_len]; decide),l2]
  have l4 : (put (put (put (put (im.code.drop 1) 702 packTail) 995 genCode) 1335 stubCode) 1354 packLast).length = 6020 := by
    rw [put_length (by rw [l3,packLast_len]; decide),l3]
  have l5 : (put (put (put (put (put (im.code.drop 1) 702 packTail) 995 genCode) 1335 stubCode) 1354 packLast) 1067 packMid).length = 6020 := by
    rw [put_length (by rw [l4,packMid_len]; decide),l4]
  have l6 : (put (put (put (put (put (put (im.code.drop 1) 702 packTail) 995 genCode) 1335 stubCode) 1354 packLast) 1067 packMid) 374 packZero).length = 6020 := by
    rw [put_length (by rw [l5,packZero_len]; decide),l5]
  have l7 : (put (put (put (put (put (put (put (im.code.drop 1) 702 packTail) 995 genCode) 1335 stubCode) 1354 packLast) 1067 packMid) 374 packZero) 943 packQuad0).length = 6020 := by
    rw [put_length (by rw [l6,packQuad0_len]; decide),l6]
  have l8 : (put (put (put (put (put (put (put (put (im.code.drop 1) 702 packTail) 995 genCode) 1335 stubCode) 1354 packLast) 1067 packMid) 374 packZero) 943 packQuad0) 831 packSlot).length = 6020 := by
    rw [put_length (by rw [l7,packSlot_len]; decide),l7]
  refine ⟨by decide,by decide,by rw [packMain_len]; decide,?_⟩
  change packMain <+: (entry :: put (put (put (put (put (put (put (put (put (im.code.drop 1) 702 packTail) 995 genCode) 1335 stubCode) 1354 packLast) 1067 packMid) 374 packZero) 943 packQuad0) 831 packSlot) 630 packMain).drop (630+1)
  rw [List.drop_succ_cons]
  exact put_at (by rw [l8]; decide)

theorem program_at (len : im.code.length = 6021)
    (boot : CodeAt (program im pre) 0x5144 embedded) :
    CodeAt (program im pre) 0x1000 [entry] ∧
    Schedule (program im pre) ∧
    CodeAt (program im pre) 0x5368 LzSg.stage := by
  obtain ⟨synth,stage⟩ := Fold91.split_code (a:=synthCode) (b:=LzSg.stage) boot
  rw [Fold91.next,synth_length] at stage
  refine ⟨?_,schedule synth,stage⟩
  apply CodeAt.of_append (pre:=[]) (post:=put (put (put (put (put (put (put (put (put (im.code.drop 1) 702 packTail) 995 genCode) 1335 stubCode) 1354 packLast) 1067 packMid) 374 packZero) 943 packQuad0) 831 packSlot) 630 packMain)
  · rfl
  · rfl
  · decide

private theorem jump {s : MachineState} {p : Word} {d : BitVec 21}
    (hf : fetch im s = some (.base (.JAL .x0 d)))
    (hp : s.pc + signExtend21 d = p) :
    Steps im s 1 1 (s.setPC p) := by
  have hs : ordinaryStep s (.base (.JAL .x0 d)) = some (s.setPC p) := by
    simp [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,MachineState.setReg,hp]
  exact Steps.step hf hs (Steps.refl _)

shrincs_block stub0Block := symRun {} stub0Code 0x24e0#64 2
shrincs_block copyHeadBlock := symRun {} copyHead 0x2500#64 3

/-- The route table written by the third pass is `routeTab` (Yukon R1). -/
theorem tab_words : Lz.natBytes 1184 Lz.sgTabNat = Survive.wordsLE routeTab := by decide +kernel

/-- Start-up steps beyond the three passes and the fold tables: the entry jump, `stub0Code`,
`copyHead`, the copy of the 148 table words and `backCode` (Yukon R1). -/
abbrev copySteps : Nat := 1 + 2 + 3 + 5 * 148 + 1

abbrev setupSteps := NttBoot.bootSteps + synthSteps + LzSg.stageSteps + 12169 + copySteps
abbrev setupCycles := NttBoot.bootCycles + synthSteps + LzSg.stageSteps + 17299 + copySteps

theorem startup {s : MachineState} (len : im.code.length = 6021)
    (boot : CodeAt (program im pre) 0x5144 embedded)
    (driverAt : CodeAt (program im pre) 0x1604 (NttBoot.driver rear))
    (tabAt : CodeAt (program im pre) 0x156c FoldGen.tabCode)
    (np : pre.length = 4896) (full : pre ++ FoldStream.dst = SigWindow.dst)
    (hp : s.pc = 0x1000) (hr0 : s.getReg .x2 = W 0xfff560)
    (empty0 : Blank s) (ld0 : DataAt (LzSg.dataC ++ LzSg.data) 0xfff560 s)
    (hz : ∀ a : Word, 0xff2970 ≤ a.toNat → (a.toNat < 0xfff560 ∨ 0x1000000 ≤ a.toNat) →
      s.getMem a = 0#64) :
    ∃ t steps cost, Steps (program im pre) s steps cost t ∧
      steps ≤ setupSteps ∧ cost ≤ setupCycles ∧
      t.pc = 0x13dc ∧ t.getReg .x2 = W 0xfe05f0 ∧
      DataAt (Ntt.data ++ List.replicate 8 0 ++ (pre ++ FoldStream.dst ++ tables ++ fixedTail)) 0xfe05f0 t ∧
      RouteTabAt t ∧
      MemEqOutside [(0xfdf000,0x1000000)] s t := by
  have hm : MEMORY_BYTES = 2 ^ 24 := rfl
  obtain ⟨hf,h,hs⟩ := program_at (pre:=pre) len boot
  have hst := stub_at (pre:=pre) len
  have hs0 : CodeAt (program im pre) 0x24e0#64 stub0Code := CodeAt.sub hst 0 2 (by decide)
  have hpB : CodeAt (program im pre) 0x24e8#64 LzSg.passBCode := CodeAt.sub hst 2 1 (by decide)
  have hpC : CodeAt (program im pre) 0x24ec#64 LzSg.passCCode := CodeAt.sub hst 3 5 (by decide)
  have hcH : CodeAt (program im pre) 0x2500#64 copyHead := CodeAt.sub hst 8 3 (by decide)
  have hcM : CodeAt (program im pre) 0x250c#64 routeCopyCode := CodeAt.sub hst 11 5 (by decide)
  have hcB : CodeAt (program im pre) 0x2520#64 backCode := CodeAt.sub hst 16 1 (by decide)
  obtain ⟨dC, dD⟩ := split_data (b := 0xfff6a0) ld0 (by rw [LzSg.dataC_length]) (by rw [LzSg.dataC_length])
  -- the entry jump and `stub0Code`
  let u00 := s.setPC 0x24e0
  have dec : decodeInstruction entry = some (.base (.JAL .x0 5344#21)) := rfl
  have su00 : Steps (program im pre) s 1 1 u00 :=
    jump ((CodeAt.fetch_at hf 0 entry rfl s hp).trans dec) (by rw [hp];rfl)
  have st0 := symRun_sound stub0Block hs0 u00 rfl (by simp only [stub0Block.res, Result.obligs, Oblig.all])
  let u0 := stub0Block.res.toState u00
  have u0pc : u0.pc = 0x52a0#64 := rfl
  have u0_2 : u0.getReg .x2 = W 0xfff6a0 := by
    rw [show u0.getReg .x2 = s.getReg .x2 + BitVec.ofNat 64 320 from rfl, hr0]; rfl
  have u0mem : ∀ q, u0.getMem q = s.getMem q := fun q =>
    (SymState.memEq_of_nil (st := stub0Block.res.st) rfl u00 _ q).trans MachineState.getMem_setPC
  obtain ⟨f,sf,fp,f2,fd,fm⟩ := FoldGen.sg_fold_run h.foldGlue tabAt u0 u0pc u0_2
    (fun i hi => (u0mem _).trans (dD i hi))
    (fun a lo hi => (u0mem _).trans (hz a (by omega) (.inl (by omega))))
  rw [← FoldGen.sg_fold_bytes] at fd
  have fm' (q : Word) (hq : q.toNat < 0xff3c90 ∨ 0xff4a40 ≤ q.toNat) : f.getMem q = s.getMem q :=
    (fm q hq).trans (u0mem q)
  have hall : DataAt (Lz.natBytes (320 + 2400) Lz.sgNatAll) 0xfff560 f := by
    rw [LzSg.dataAll_eq]
    intro i hi
    rw [List.length_append, LzSg.dataC_length, LzSg.data_length] at hi
    exact (fm' _ (.inr (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega))).trans (ld0 i (by
      rw [List.length_append, LzSg.dataC_length, LzSg.data_length]; exact hi))
  obtain ⟨u,k,hk,uk,up,ld,lc,lt,um⟩ :=
    LzSg.run hs (CodeAt.sub h.prepare 0 3 (by decide)) hpB hpC
      SigWindow.dst_len dst_match RankBoot.sgCompact_len comp_match f fp f2 hall fd
      (fun a lo hor => (fm' a (by omega)).trans (hz a lo (by omega)))
  have hk' : k ≤ 90853 := hk
  -- the route table to 0xfdf000
  rw [tab_words] at lt
  have st1 := symRun_sound copyHeadBlock hcH u up (by simp only [copyHeadBlock.res, Result.obligs, Oblig.all])
  let u1 := copyHeadBlock.res.toState u
  have u1pc : u1.pc = 0x250c#64 := rfl
  have u1_10 : u1.getReg .x10 = cw 0xff5000 := rfl
  have u1_11 : u1.getReg .x11 = cw 0xfdf000 := rfl
  have u1_12 : u1.getReg .x12 = cw (0xff5000 + 8 * 148) := rfl
  have u1mem : ∀ q, u1.getMem q = u.getMem q := SymState.memEq_of_nil (st := copyHeadBlock.res.st) rfl u _
  obtain ⟨u2,su2,u2pc,_,u2m,u2c⟩ := routeCopy_run (n := 148) hcM u1pc (by decide) u1_10 u1_11 u1_12
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have decB : decodeInstruction 0x4990206f#32 = some (.base (.JAL .x0 11416#21)) := rfl
  have hfB : fetch (program im pre) u2 = some (.base (.JAL .x0 11416#21)) :=
    (CodeAt.fetch_at hcB 0 0x4990206f#32 rfl u2 (u2pc.trans (by decide))).trans decB
  have su3 : Steps (program im pre) u2 1 1 (u2.setPC 0x51b8) := jump hfB (by rw [u2pc]; rfl)
  let u3 := u2.setPC 0x51b8
  have u3m : ∀ q : Word, (q.toNat < 0xfdf000 ∨ 0xfdf4a0 ≤ q.toNat) → u3.getMem q = u.getMem q := by
    intro q hq
    simp only [u3, MachineState.getMem_setPC]
    rw [u2m q (by
      intro r hr; rw [List.mem_singleton] at hr; subst hr; simp only; omega), u1mem]
  have route3 : RouteTabAt u3 := by
    intro i hi
    have hc := u2c i hi
    unfold ccell at hc
    simp only [u3, MachineState.getMem_setPC]
    rw [hc, u1mem]
    exact RankBoot.CwGen.dataAt_word lt (by rw [routeTab_length]; exact hi)
  have su : Steps (program im pre) s (1+2+12169+k+3+5*148+1) (1+2+17299+k+3+5*148+1) u3 :=
    (((((su00.trans st0).trans sf).trans uk).trans st1).trans su2).trans su3
  have um' (q : Word) (hq : q.toNat < 0xfdf000 ∨ 0x1000000 ≤ q.toNat) :
      u3.getMem q = s.getMem q :=
    (u3m q (by omega)).trans ((um q (by simp;omega)).trans (fm' q (by omega)))
  have empty : Blank u3 := by
    intro q lq uq
    have hq : (W q).toNat = q := bv_ofNat_toNat_of_lt (by omega)
    rw [u3m _ (.inr (by rw [hq]; omega)), um _ (by simp; omega), fm' _ (.inl (by rw [hq]; omega))]
    exact empty0 q lq uq
  have ld3 : DataAt SigWindow.dst 0xff2970 u3 := keep_data ld (fun x lo hi => u3m x (.inr (by
    rw [SigWindow.dst_len] at hi; omega))) (by rw [SigWindow.dst_len]; decide)
  have lc3 : DataAt RankBoot.sgCompact 0xfffb20 u3 := keep_data lc (fun x lo hi => u3m x (.inr (by
    omega))) (by rw [RankBoot.sgCompact_len]; decide)
  have hg := gen_at (pre:=pre) len
  have hloop : CodeAt (program im pre) 0x1f90 (RankBoot.CwGen.sl 13 71) := CodeAt.sub hg 0 71 (by decide)
  have hback : CodeAt (program im pre) 0x20ac [0x22c0306f#32] := CodeAt.sub hg 71 1 (by decide)
  obtain ⟨v,uv,vp,vr,vz,vd,vm⟩ := restore (s:=u3) h rfl empty ld3 lc3 np hloop hback full
  obtain ⟨x,i,c,vx,hi,hc',xp,xr,xd,xm⟩ :=
    install (s:=v) (a:=0xfe05f0) (suffix:=pre ++ FoldStream.dst ++ tables ++ fixedTail) driverAt ⟨2096368#21,rfl,rfl⟩ vp vr (by decide)
      (by rw [List.length_append,List.length_append,List.length_append,np,FoldStream.dst_len,table_bytes,tail_len];decide) vz vd
  refine ⟨x,_,_,(su.trans uv).trans vx,?_,?_,xp,xr,xd,?_,?_⟩
  · unfold setupSteps synthSteps bootSteps LzSg.stageSteps copySteps;omega
  · unfold setupCycles synthSteps bootCycles LzSg.stageSteps copySteps;omega
  · refine route3.keep fun q lo hi => ?_
    have out : q.toNat < 0xfe05f0 ∨ 0x1000000 ≤ q.toNat := .inl (by omega)
    exact (xm q (by simp; omega)).trans (vm q (by simp; omega))
  · intro q hq
    have out : q.toNat < 0xfdf000 ∨ 0x1000000 ≤ q.toNat := hq _ (List.mem_cons_self ..)
    exact (xm q (by simp at hq ⊢;omega)).trans ((vm q (by simp at hq ⊢;omega)).trans (um' q out))

end ShrincsGolfCandidate.S2769.Machine.DpBoot
