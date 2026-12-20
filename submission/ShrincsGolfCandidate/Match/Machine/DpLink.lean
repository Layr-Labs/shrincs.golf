-- Modified 2026-12-19 (Yukon, size trim): doc and block comments removed to keep the submission under the 32 MiB limit; no code change.
-- Modified 2026-12-19 (Yukon, signer 2B): the runtime is 5,422 words (the route block moved to 0x2700), so the K book header is at 0x64b8 (image 5,439 words); the two muladd calls are re-encoded.
-- Modified 2026-12-19 (Yukon, signer M1): the runtime is 5,585 words (the tail moved into the words after the leaf chain loop), so the K book header is at 0x6744 (image 5,602 words).
-- Modified 2026-12-19 (Yukon, signer D): K's rows/end/jumps (`bookWords`) at 0x23e4 (hole [0x23e4, 0x24b0)); `genWords` is the book header + jump at 0x6bac (image 5,884 words).
-- Modified 2026-12-19 (Yukon, signer G): two outermost `put`s: C's F generator and K's set-up at 0x2288 (`holeWords`, over S's nops), K's book header at 0x2414 (`bookWords`, over the unused `Guard.pickCode` copy); `genWords` is K's rows/end (image 5,912 words).
-- Modified 2026-12-19 (Yukon, signer K): the book generator (`LzSg.kBody` and its exit jump) joins `genWords` at 0x6c30 (image 5,900 -> 5,965 words); the stored segment and the fold glue's descriptors move up 736 bytes (0xfff680 -> 0xfff960, 0xfff7c0 -> 0xfffaa0); `startup` passes the generator to `LzSg.run`.
-- Modified 2026-12-18 (Yukon, signer S): the runtime is 5,867 words (the chains block moved into the lower search's old walk words), so the F table generator sits at 0x6bac (exit jump at 0x6c2c) and the image is 5,900 words.
-- Modified 2026-12-18 (Yukon, signer C): the F table generator (`genWords`: `LzSg.gBody` and its exit jump) is appended to the image at 0x6d1c (5959 -> 5992 words; `pre_app`, `fgen_at`); the stored segment and the fold glue's descriptors move up 288 bytes (0xfff560 -> 0xfff680, 0xfff6a0 -> 0xfff7c0); `startup` passes the generator to `LzSg.run`, which bounds steps and cycles separately.
-- Modified 2026-12-18 (Yukon, signer B): the header and three nops (`hdrWords`, 72 words) are written over the signer's third sorter copy at 0x19dc (innermost `put`, `holes` gains [0x19dc, 0x1afc), `hdr_at`); the runtime and the signer image are 5,959 words.
-- Modified 2026-12-18 (Yukon, signer A): the zeroing's jump on (`zeroWords`, at 0x15f8) reaches the packer at 0x4274 (`jumpUp 2917`); the runtime and the signer image are 6,028 words.
-- Modified 2026-12-18 (Yukon, merge M5: stage 4's limb zeroing moved into the dead NOP pad at 0x15dc, on iwantaname21's PR 1027 (733dc9e1), with hashsmasher420's gen-in-holes machinery from PR 1017 (dff842df)): `zeroWords` (stage 4's limb zeroing with its jump on, 8 words) is written over the dead NOP pad at 0x15dc (a sixth `put`, outermost; `holes` gains [0x15dc, 0x15fc); `zero_at`); the runtime and the signer image are 6,103 words.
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

theorem sg_fold_run {im : Image} (hg : CodeAt im 0x52a0#64 DpBoot.glueCode)
    (hT : CodeAt im 0x156c#64 tabCode)
    (s : MachineState) (hpc : s.pc = 0x52a0#64) (hx2 : s.getReg .x2 = W 0xfffaa0)
    (hD : DataAt LzSg.data 0xfffaa0 s)
    (hz : ∀ k : Word, 0xff3c90 ≤ k.toNat → k.toNat < 0xff4a40 → s.getMem k = 0#64) :
    ∃ t, Steps im s 12169 17299 t ∧ t.pc = 0x5368#64 ∧ t.getReg .x2 = W 0xfffac4 ∧
      DataAt (paddedFoldTable (row91 1) ++ paddedFoldTable (row91 0)) 0xff3c90 t ∧
      (∀ k : Word, (k.toNat < 0xff3c90 ∨ 0xff4a40 ≤ k.toNat) → t.getMem k = s.getMem k) := by
  have hmem : MEMORY_BYTES = 2 ^ 24 := rfl
  have hlen : LzSg.data.length = 1376 := LzSg.data_length
  have lenO : (tabCells 7 43 descOdd).length = 388 := by rw [tabCells_length _ _ _ (by decide)]; rfl
  have lenE : (tabCells 6 54 descEven).length = 487 := by rw [tabCells_length _ _ _ (by decide)]; rfl
  -- t5, t6, a2, a3, a0
  have hc1 : CodeAt im 0x52a0#64 sgG1Code := CodeAt.sub hg 0 6 (by decide)
  have st1 := symRun_sound sgG1Block hc1 s hpc (by simp only [sgG1Block.res, Result.obligs, Oblig.all])
  let u1 := sgG1Block.res.toState s
  have hu1_pc : u1.pc = 0x52b8#64 := rfl
  have hu1_mem : ∀ a, u1.getMem a = s.getMem a := SymState.memEq_of_nil (st := sgG1Block.res.st) rfl s _
  have hu1_2 : u1.getReg .x2 = W 0xfffaa0 := hx2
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
  have hdescO : ∀ i < 9, (u2.getHalfword (W (0xfffaa0 + 2 * i))).toNat = descOdd.getD i 0 := by
    intro i hi
    have e0 : u2.getHalfword (W (0xfffaa0 + 2 * i)) = s.getHalfword (W (0xfffaa0 + 2 * i)) := by
      unfold MachineState.getHalfword; rw [hu2_mem]
    rw [e0, half_of_dataAt hD (by decide) (by rw [hlen]; decide) i (by rw [hlen]; omega), sg_desc_odd i hi]
  obtain ⟨u3, hr3, hu3_pc, hw3, hu3_10, hu3_2, hu3_pres⟩ :=
    tab_run hT (m := 7) (w := 43) (base := 0xff3c90) (dp := 0xfffaa0) (ds := descOdd) (by decide) (by decide)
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
  have hu4_2 : u4.getReg .x2 = W 0xfffab2 := hu3_2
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
  have hdescE : ∀ i < 9, (u5.getHalfword (W (0xfffab2 + 2 * i))).toNat = descEven.getD i 0 := by
    intro i hi
    have e0 : u5.getHalfword (W (0xfffab2 + 2 * i)) = s.getHalfword (W (0xfffaa0 + 2 * (9 + i))) := by
      rw [show 0xfffab2 + 2 * i = 0xfffaa0 + 2 * (9 + i) by omega]
      have e1 : u5.getHalfword (W (0xfffaa0 + 2 * (9 + i))) = u3.getHalfword (W (0xfffaa0 + 2 * (9 + i))) := by
        unfold MachineState.getHalfword; rw [hu5_mem]
      rw [e1, hw3.half (by omega) (by omega) (Or.inr (by rw [lenO] <;> omega))]
      unfold MachineState.getHalfword; rw [hu2_mem]
    rw [e0, half_of_dataAt hD (by decide) (by rw [hlen]; decide) (9 + i) (by rw [hlen]; omega), sg_desc_even i hi]
  obtain ⟨u6, hr6, hu6_pc, hw6, -, hu6_2, -⟩ :=
    tab_run hT (m := 6) (w := 54) (base := 0xff42a0) (dp := 0xfffab2) (ds := descEven) (by decide) (by decide)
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


namespace ShrincsGolfCandidate.S2769.Machine.DpBoot

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open NttBoot Survive WDp

set_option maxRecDepth 8000
set_option maxHeartbeats 1400000


def entry := 0x4e00106f#32
def rear := 0xcf1ff06f#32

def embedded := synthCode ++ LzSg.stage
theorem embedded_length : embedded.length = 173 := by
  rw [embedded,List.length_append,synth_length,LzSg.stage_length]

def genCode : List (BitVec 32) := RankBoot.CwGen.sl 13 71 ++ [0x22c0306f#32]

theorem loop_len : (RankBoot.CwGen.sl 13 71).length = 71 := rfl

theorem genCode_len : genCode.length = 72 := by
  rw [genCode,List.length_append,loop_len]; rfl

def packTail : List (BitVec 32) :=
  [0x1655593#32, 0xf5f593#32, 0x2e58593#32, 0x1755613#32, 0x1f867613#32, 0x47860613#32, 0xc55513#32, 0x3ff57513#32,
   0x6b303#32, 0x86b383#32, 0x2068693#32, 0x2a3de33#32, 0x2a3feb3#32, 0x20e9e93#32, 0x2035293#32, 0x5eeeb3#32,
   0x2aed3b3#32, 0x2aefeb3#32, 0x20e9e93#32, 0x2031293#32, 0x202d293#32, 0x5eeeb3#32, 0x2aed2b3#32, 0x2039393#32,
   0x53e533#32, 0xbe52b3#32, 0xc70333#32, 0x533023#32, 0x58613#32, 0x4000293#32, 0x40c282b3#32, 0x5e15b3#32,
   0x55d5b3#32, 0x11512b3#32, 0x5862b3#32, 0x57b023#32, 0x878793#32, 0x155813#32, 0xfff8c293#32, 0x585833#32,
   0x2f80006f#32, 0x1863583#32, 0x7f57393#32, 0x139393#32, 0x138393#32, 0x27585b3#32, 0x1063303#32, 0x6585b3#32,
   0x755513#32, 0x7f57293#32, 0x828293#32, 0x25585b3#32, 0x863303#32, 0x6585b3#32, 0x25383b3#32, 0x755513#32,
   0xff57293#32, 0x25585b3#32, 0x63303#32, 0x6585b3#32, 0x25383b3#32, 0x855513#32, 0x2750533#32, 0xfe060613#32,
   0x3690006f#32,
   0x3e20537#32, 0xfc350513#32, 0xf99fffef#32, 0x21e20537#32, 0xfc350513#32, 0xf8dfffef#32, 0x6c15537#32, 0x98050513#32,
   0xf81fffef#32, 0x2100f13#32, 0x21e20537#32, 0xfc350513#32, 0xf71fffef#32, 0xffff0f13#32, 0xfe0f18e3#32, 0xf10006f#32]

theorem packTail_len : packTail.length = 81 := rfl

def packLast : List (BitVec 32) :=
  [0x23d3b537#32, 0xb2850513#32, 0xe6cfffef#32,
   0x3073583#32, 0x1fe00293#32, 0x25585b3#32, 0x2873283#32, 0x5585b3#32, 0x300293#32, 0x25585b3#32, 0x2073283#32,
   0x5585b3#32, 0x500293#32, 0x25585b3#32, 0x1873283#32, 0x5585b3#32, 0x800293#32, 0x25585b3#32, 0x1073283#32,
   0x5585b3#32, 0x300293#32, 0x25585b3#32, 0x873283#32, 0x5585b3#32, 0x800293#32, 0x25585b3#32, 0x73283#32,
   0x5585b3#32, 0x83ac537#32, 0xd0050513#32, 0x1c000fef#32, 0x2637#32, 0x80060613#32, 0x26b7#32, 0x92068693#32,
   0x63503#32, 0x863303#32, 0x2031313#32, 0x656533#32, 0x11512b3#32, 0x5862b3#32, 0x57b023#32, 0x878793#32,
   0x155813#32, 0xfff8c293#32, 0x585833#32, 0x1060613#32, 0xfcd668e3#32, 0x63583#32, 0x863303#32, 0x2031313#32,
   0x65e5b3#32, 0x3300613#32, 0x895fffef#32, 0x107b023#32, 0x8067#32]

theorem packLast_len : packLast.length = 56 := rfl

def packMid : List (BitVec 32) :=
  [0x21c70537#32, 0xfc350513#32, 0xae9fffef#32, 0x21c28537#32, 0xfc350513#32, 0xaddfffef#32, 0x21c10537#32, 0xfc350513#32,
   0xad1fffef#32, 0x21c18537#32, 0xfc350513#32, 0xac5fffef#32, 0x21e20537#32, 0xfc350513#32, 0xab9fffef#32, 0xb15ff06f#32]

theorem packMid_len : packMid.length = 16 := rfl

def zeroWords : List (BitVec 32) :=
  [0x000022b7#32, 0x80028293#32, 0x00002337#32, 0x93030313#32, 0x0002b023#32, 0x00828293#32, 0xfe62ece3#32, 0x5950206f#32]

theorem zeroWords_len : zeroWords.length = 8 := rfl

def hdrWords : List (BitVec 32) :=
  [0x0001a2b7#32, 0x0002b303#32, 0x0082b383#32, 0x000012b7#32, 0x0662b023#32, 0x0672b423#32, 0x00003337#32, 0x52033383#32,
   0x52833403#32, 0x0133d393#32, 0x02d41493#32, 0x009383b3#32, 0x01345413#32, 0x000884b7#32, 0xc9948493#32, 0x02945533#32,
   0x029475b3#32, 0x02059593#32, 0x0203d613#32, 0x00c585b3#32, 0x0295d633#32, 0x0295f5b3#32, 0x02059593#32, 0x02039393#32,
   0x0203d393#32, 0x007585b3#32, 0x0295d5b3#32, 0x02061613#32, 0x00b605b3#32, 0x08b2b823#32, 0x08a2bc23#32, 0x00001937#32,
   0x50090913#32, 0x00fff637#32, 0xfb060613#32, 0x6ac03fef#32, 0x0615b313#32, 0x00134313#32, 0x006585b3#32, 0x07e5b313#32,
   0x00134313#32, 0x006585b3#32, 0x00b93023#32, 0x00890913#32, 0x00ffe637#32, 0x7b060613#32, 0x68003fef#32, 0x00b93023#32,
   0x00890913#32, 0x06090993#32, 0x00ffd637#32, 0xf8060613#32, 0x66803fef#32, 0x00b93023#32, 0x00890913#32, 0xff3916e3#32,
   0x00ffd637#32, 0x38060613#32, 0x65003fef#32, 0x06f5b313#32, 0x00134313#32, 0x006585b3#32, 0x00b93023#32, 0x00fa0137#32,
   0x000042b7#32, 0x274280e7#32, 0x00100293#32, 0x00000513#32, 0x00000073#32, 0x00000013#32, 0x00000013#32, 0x00000013#32]

theorem hdrWords_len : hdrWords.length = 72 := rfl

def stub0Code : List (BitVec 32) := [0x14010113#32, 0x5bd0206f#32]
def copyHead : List (BitVec 32) := [0x00fdf5b7#32, 0x00ff5537#32, 0x4a050613#32]
def backCode : List (BitVec 32) := [0x4990206f#32]


section CopyLoop
open ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers

variable {im : Image} {pc : Word} {s t : MachineState} {a b n : Nat}

private abbrev cw (n : Nat) : Word := BitVec.ofNat 64 n
private def ccell (s : MachineState) (a : Nat) : Word := s.getMem (BitVec.ofNat 64 a)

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

def stubCode : List (BitVec 32) :=
  stub0Code ++ LzSg.passBCode ++ LzSg.passCCode ++ copyHead ++ routeCopyCode ++ backCode

theorem stubCode_len : stubCode.length = 17 := rfl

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

-- Merge M5: `[0x15dc, 0x15fc)` (the NOP pad before the NTT driver, Yukon X1b) takes stage 4's limb zeroing
-- (`zeroWords`).
def holes : List (Nat × Nat) := [(0x15dc, 0x15fc), (0x19dc, 0x1afc), (0x1afc, 0x1c40), (0x1f90, 0x20f0), (0x2288, 0x2324), (0x23e4, 0x24b0), (0x24e0, 0x2524), (0x252c, 0x260c)]

def clear (a n : Nat) : Bool :=
  decide (0x1004 ≤ a) && holes.all fun h => decide (a + 4 * n ≤ h.1) || decide (h.2 ≤ a)

def genWords : List (BitVec 32) := LzSg.kBookCode ++ LzSg.kBookJ

theorem genWords_len : genWords.length = 17 := rfl

def holeWords : List (BitVec 32) := LzSg.gBody ++ LzSg.gExitCode ++ LzSg.kSetCode ++ LzSg.kSetJ

theorem holeWords_len : holeWords.length = 39 := rfl

def bookWords : List (BitVec 32) := LzSg.kRowCode ++ LzSg.kEndCode ++ LzSg.kExitCode ++ LzSg.kLoopJ

theorem bookWords_len : bookWords.length = 45 := rfl

theorem pre_app {α : Type} {ws l g : List α} {k : Nat} (h : ws <+: l.drop k) : ws <+: (l ++ g).drop k := by
  by_cases hk : k ≤ l.length
  · rw [List.drop_append_of_le_length hk]; exact h.trans (List.prefix_append _ _)
  · rw [List.drop_eq_nil_of_le (by omega)] at h
    rw [List.prefix_nil.mp h]; exact List.nil_prefix

def program (im : Image) (_pre : List Byte) : Image :=
  ⟨(entry :: put (put (put (put (put (put (put (put (put (im.code.drop 1) 630 hdrWords) 702 packTail) 995 genCode) 1335 stubCode) 1354 packLast) 1067 packMid) 374 zeroWords) 1185 holeWords) 1272 bookWords) ++ genWords,LzSg.dataC ++ LzSg.data⟩

variable {im : Image} {pre : List Byte}

theorem code_at {p : Word} {ws : List (BitVec 32)}
    (hc : CodeAt im p ws) (lo : clear p.toNat ws.length = true) : CodeAt (program im pre) p ws := by
  obtain ⟨l,al,last,pref⟩ := hc
  refine ⟨l,al,last,?_⟩
  simp [clear,holes] at lo
  let j := (p.toNat-0x1000)/4
  have e : (p.toNat-0x1000)/4 = (j-1)+1 := by unfold j; omega
  change ws <+: ((entry :: put (put (put (put (put (put (put (put (put (im.code.drop 1) 630 hdrWords) 702 packTail) 995 genCode) 1335 stubCode) 1354 packLast) 1067 packMid) 374 zeroWords) 1185 holeWords) 1272 bookWords) ++ genWords).drop _
  apply pre_app
  rw [e,List.drop_succ_cons]
  have pref' : ws <+: (im.code.drop 1).drop (j-1) := by
    rw [List.drop_drop,show 1+(j-1) = (p.toNat-0x1000)/4 by unfold j; omega]; exact pref
  refine put_prefix (put_prefix (put_prefix (put_prefix (put_prefix (put_prefix (put_prefix (put_prefix (put_prefix pref' ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_
  · rw [hdrWords_len]; unfold j; omega
  · rw [packTail_len]; unfold j; omega
  · rw [genCode_len]; unfold j; omega
  · rw [stubCode_len]; unfold j; omega
  · rw [packLast_len]; unfold j; omega
  · rw [packMid_len]; unfold j; omega
  · rw [zeroWords_len]; unfold j; omega
  · rw [holeWords_len]; unfold j; omega
  · rw [bookWords_len]; unfold j; omega

theorem clear_of_ge {a : Nat} (n : Nat) (h : 0x260c ≤ a) : clear a n = true := by
  simp [clear,holes]; omega

theorem inner_len (len : im.code.length = 5422) : (put (put (put (put (put (put (put (im.code.drop 1) 630 hdrWords) 702 packTail) 995 genCode) 1335 stubCode) 1354 packLast) 1067 packMid) 374 zeroWords).length = 5421 := by
  have l0' : (im.code.drop 1).length = 5421 := by rw [List.length_drop,len]
  have l0 : (put (im.code.drop 1) 630 hdrWords).length = 5421 := by
    rw [put_length (by rw [l0',hdrWords_len]; decide),l0']
  have l1 : (put (put (im.code.drop 1) 630 hdrWords) 702 packTail).length = 5421 := by
    rw [put_length (by rw [l0,packTail_len]; decide),l0]
  have l2 : (put (put (put (im.code.drop 1) 630 hdrWords) 702 packTail) 995 genCode).length = 5421 := by
    rw [put_length (by rw [l1,genCode_len]; decide),l1]
  have l3 : (put (put (put (put (im.code.drop 1) 630 hdrWords) 702 packTail) 995 genCode) 1335 stubCode).length = 5421 := by
    rw [put_length (by rw [l2,stubCode_len]; decide),l2]
  have l4 : (put (put (put (put (put (im.code.drop 1) 630 hdrWords) 702 packTail) 995 genCode) 1335 stubCode) 1354 packLast).length = 5421 := by
    rw [put_length (by rw [l3,packLast_len]; decide),l3]
  have l5 : (put (put (put (put (put (put (im.code.drop 1) 630 hdrWords) 702 packTail) 995 genCode) 1335 stubCode) 1354 packLast) 1067 packMid).length = 5421 := by
    rw [put_length (by rw [l4,packMid_len]; decide),l4]
  rw [put_length (by rw [l5,zeroWords_len]; decide),l5]

theorem program_length (len : im.code.length = 5422) :
    (program im pre).code.length = 5439 := by
  have l6 := inner_len (im := im) len
  show ((entry :: put (put (put (put (put (put (put (put (put (im.code.drop 1) 630 hdrWords) 702 packTail) 995 genCode) 1335 stubCode) 1354 packLast) 1067 packMid) 374 zeroWords) 1185 holeWords) 1272 bookWords) ++ genWords).length = 5439
  have l7 : (put (put (put (put (put (put (put (put (im.code.drop 1) 630 hdrWords) 702 packTail) 995 genCode) 1335 stubCode) 1354 packLast) 1067 packMid) 374 zeroWords) 1185 holeWords).length = 5421 := by
    rw [put_length (by rw [l6,holeWords_len]; decide),l6]
  rw [List.length_append,genWords_len,List.length_cons,put_length (by rw [l7,bookWords_len]; decide),l7]

theorem pack_at (len : im.code.length = 5422) : CodeAt (program im pre) 0x1afc packTail := by
  have l0' : (im.code.drop 1).length = 5421 := by rw [List.length_drop,len]
  have l0 : (put (im.code.drop 1) 630 hdrWords).length = 5421 := by
    rw [put_length (by rw [l0',hdrWords_len]; decide),l0']
  refine ⟨by decide,by decide,by rw [packTail_len]; decide,?_⟩
  change packTail <+: ((entry :: put (put (put (put (put (put (put (put (put (im.code.drop 1) 630 hdrWords) 702 packTail) 995 genCode) 1335 stubCode) 1354 packLast) 1067 packMid) 374 zeroWords) 1185 holeWords) 1272 bookWords) ++ genWords).drop (702+1)
  apply pre_app
  rw [List.drop_succ_cons]
  exact put_prefix (put_prefix (put_prefix (put_prefix (put_prefix (put_prefix (put_prefix (put_at (by rw [l0]; decide))
    (by rw [packTail_len]; decide)) (by rw [packTail_len]; decide)) (by rw [packTail_len]; decide))
    (by rw [packTail_len]; decide)) (by rw [packTail_len]; decide))
    (by rw [packTail_len]; decide)) (by rw [packTail_len]; decide)

theorem gen_at (len : im.code.length = 5422) : CodeAt (program im pre) 0x1f90 genCode := by
  have l0' : (im.code.drop 1).length = 5421 := by rw [List.length_drop,len]
  have l0 : (put (im.code.drop 1) 630 hdrWords).length = 5421 := by
    rw [put_length (by rw [l0',hdrWords_len]; decide),l0']
  have l1 : (put (put (im.code.drop 1) 630 hdrWords) 702 packTail).length = 5421 := by
    rw [put_length (by rw [l0,packTail_len]; decide),l0]
  refine ⟨by decide,by decide,by rw [genCode_len]; decide,?_⟩
  change genCode <+: ((entry :: put (put (put (put (put (put (put (put (put (im.code.drop 1) 630 hdrWords) 702 packTail) 995 genCode) 1335 stubCode) 1354 packLast) 1067 packMid) 374 zeroWords) 1185 holeWords) 1272 bookWords) ++ genWords).drop (995+1)
  apply pre_app
  rw [List.drop_succ_cons]
  exact put_prefix (put_prefix (put_prefix (put_prefix (put_prefix (put_prefix (put_at (by rw [l1]; decide)) (by rw [genCode_len]; decide))
    (by rw [genCode_len]; decide)) (by rw [genCode_len]; decide)) (by rw [genCode_len]; decide))
    (by rw [genCode_len]; decide)) (by rw [genCode_len]; decide)

theorem stub_at (len : im.code.length = 5422) : CodeAt (program im pre) 0x24e0 stubCode := by
  have l0' : (im.code.drop 1).length = 5421 := by rw [List.length_drop,len]
  have l0 : (put (im.code.drop 1) 630 hdrWords).length = 5421 := by
    rw [put_length (by rw [l0',hdrWords_len]; decide),l0']
  have l1 : (put (put (im.code.drop 1) 630 hdrWords) 702 packTail).length = 5421 := by
    rw [put_length (by rw [l0,packTail_len]; decide),l0]
  have l2 : (put (put (put (im.code.drop 1) 630 hdrWords) 702 packTail) 995 genCode).length = 5421 := by
    rw [put_length (by rw [l1,genCode_len]; decide),l1]
  refine ⟨by decide,by decide,by rw [stubCode_len]; decide,?_⟩
  change stubCode <+: ((entry :: put (put (put (put (put (put (put (put (put (im.code.drop 1) 630 hdrWords) 702 packTail) 995 genCode) 1335 stubCode) 1354 packLast) 1067 packMid) 374 zeroWords) 1185 holeWords) 1272 bookWords) ++ genWords).drop (1335+1)
  apply pre_app
  rw [List.drop_succ_cons]
  exact put_prefix (put_prefix (put_prefix (put_prefix (put_prefix (put_at (by rw [l2]; decide)) (by rw [stubCode_len]; decide))
    (by rw [stubCode_len]; decide)) (by rw [stubCode_len]; decide))
    (by rw [stubCode_len]; decide)) (by rw [stubCode_len]; decide)

theorem last_at (len : im.code.length = 5422) : CodeAt (program im pre) 0x252c packLast := by
  have l0' : (im.code.drop 1).length = 5421 := by rw [List.length_drop,len]
  have l0 : (put (im.code.drop 1) 630 hdrWords).length = 5421 := by
    rw [put_length (by rw [l0',hdrWords_len]; decide),l0']
  have l1 : (put (put (im.code.drop 1) 630 hdrWords) 702 packTail).length = 5421 := by
    rw [put_length (by rw [l0,packTail_len]; decide),l0]
  have l2 : (put (put (put (im.code.drop 1) 630 hdrWords) 702 packTail) 995 genCode).length = 5421 := by
    rw [put_length (by rw [l1,genCode_len]; decide),l1]
  have l3 : (put (put (put (put (im.code.drop 1) 630 hdrWords) 702 packTail) 995 genCode) 1335 stubCode).length = 5421 := by
    rw [put_length (by rw [l2,stubCode_len]; decide),l2]
  refine ⟨by decide,by decide,by rw [packLast_len]; decide,?_⟩
  change packLast <+: ((entry :: put (put (put (put (put (put (put (put (put (im.code.drop 1) 630 hdrWords) 702 packTail) 995 genCode) 1335 stubCode) 1354 packLast) 1067 packMid) 374 zeroWords) 1185 holeWords) 1272 bookWords) ++ genWords).drop (1354+1)
  apply pre_app
  rw [List.drop_succ_cons]
  exact put_prefix (put_prefix (put_prefix (put_prefix (put_at (by rw [l3]; decide)) (by rw [packLast_len]; decide))
    (by rw [packLast_len]; decide))
    (by rw [packLast_len]; decide)) (by rw [packLast_len]; decide)

theorem mid_at (len : im.code.length = 5422) : CodeAt (program im pre) 0x20b0 packMid := by
  have l0' : (im.code.drop 1).length = 5421 := by rw [List.length_drop,len]
  have l0 : (put (im.code.drop 1) 630 hdrWords).length = 5421 := by
    rw [put_length (by rw [l0',hdrWords_len]; decide),l0']
  have l1 : (put (put (im.code.drop 1) 630 hdrWords) 702 packTail).length = 5421 := by
    rw [put_length (by rw [l0,packTail_len]; decide),l0]
  have l2 : (put (put (put (im.code.drop 1) 630 hdrWords) 702 packTail) 995 genCode).length = 5421 := by
    rw [put_length (by rw [l1,genCode_len]; decide),l1]
  have l3 : (put (put (put (put (im.code.drop 1) 630 hdrWords) 702 packTail) 995 genCode) 1335 stubCode).length = 5421 := by
    rw [put_length (by rw [l2,stubCode_len]; decide),l2]
  have l4 : (put (put (put (put (put (im.code.drop 1) 630 hdrWords) 702 packTail) 995 genCode) 1335 stubCode) 1354 packLast).length = 5421 := by
    rw [put_length (by rw [l3,packLast_len]; decide),l3]
  refine ⟨by decide,by decide,by rw [packMid_len]; decide,?_⟩
  change packMid <+: ((entry :: put (put (put (put (put (put (put (put (put (im.code.drop 1) 630 hdrWords) 702 packTail) 995 genCode) 1335 stubCode) 1354 packLast) 1067 packMid) 374 zeroWords) 1185 holeWords) 1272 bookWords) ++ genWords).drop (1067+1)
  apply pre_app
  rw [List.drop_succ_cons]
  exact put_prefix (put_prefix (put_prefix (put_at (by rw [l4]; decide)) (by rw [packMid_len]; decide))
    (by rw [packMid_len]; decide)) (by rw [packMid_len]; decide)

theorem zero_at (len : im.code.length = 5422) : CodeAt (program im pre) 0x15dc zeroWords := by
  have l0' : (im.code.drop 1).length = 5421 := by rw [List.length_drop,len]
  have l0 : (put (im.code.drop 1) 630 hdrWords).length = 5421 := by
    rw [put_length (by rw [l0',hdrWords_len]; decide),l0']
  have l1 : (put (put (im.code.drop 1) 630 hdrWords) 702 packTail).length = 5421 := by
    rw [put_length (by rw [l0,packTail_len]; decide),l0]
  have l2 : (put (put (put (im.code.drop 1) 630 hdrWords) 702 packTail) 995 genCode).length = 5421 := by
    rw [put_length (by rw [l1,genCode_len]; decide),l1]
  have l3 : (put (put (put (put (im.code.drop 1) 630 hdrWords) 702 packTail) 995 genCode) 1335 stubCode).length = 5421 := by
    rw [put_length (by rw [l2,stubCode_len]; decide),l2]
  have l4 : (put (put (put (put (put (im.code.drop 1) 630 hdrWords) 702 packTail) 995 genCode) 1335 stubCode) 1354 packLast).length = 5421 := by
    rw [put_length (by rw [l3,packLast_len]; decide),l3]
  have l5 : (put (put (put (put (put (put (im.code.drop 1) 630 hdrWords) 702 packTail) 995 genCode) 1335 stubCode) 1354 packLast) 1067 packMid).length = 5421 := by
    rw [put_length (by rw [l4,packMid_len]; decide),l4]
  refine ⟨by decide,by decide,by rw [zeroWords_len]; decide,?_⟩
  change zeroWords <+: ((entry :: put (put (put (put (put (put (put (put (put (im.code.drop 1) 630 hdrWords) 702 packTail) 995 genCode) 1335 stubCode) 1354 packLast) 1067 packMid) 374 zeroWords) 1185 holeWords) 1272 bookWords) ++ genWords).drop (374+1)
  apply pre_app
  rw [List.drop_succ_cons]
  exact put_prefix (put_prefix (put_at (by rw [l5]; decide)) (by rw [zeroWords_len]; decide))
    (by rw [zeroWords_len]; decide)

theorem hole_at (len : im.code.length = 5422) : CodeAt (program im pre) 0x2288 holeWords := by
  have l6 := inner_len (im := im) len
  refine ⟨by decide,by decide,by rw [holeWords_len]; decide,?_⟩
  change holeWords <+: ((entry :: put (put (put (put (put (put (put (put (put (im.code.drop 1) 630 hdrWords) 702 packTail) 995 genCode) 1335 stubCode) 1354 packLast) 1067 packMid) 374 zeroWords) 1185 holeWords) 1272 bookWords) ++ genWords).drop (1185+1)
  apply pre_app
  rw [List.drop_succ_cons]
  exact put_prefix (put_at (by rw [l6]; decide)) (by rw [holeWords_len]; decide)

theorem book_at (len : im.code.length = 5422) : CodeAt (program im pre) 0x23e4 bookWords := by
  have l6 := inner_len (im := im) len
  have l7 : (put (put (put (put (put (put (put (put (im.code.drop 1) 630 hdrWords) 702 packTail) 995 genCode) 1335 stubCode) 1354 packLast) 1067 packMid) 374 zeroWords) 1185 holeWords).length = 5421 := by
    rw [put_length (by rw [l6,holeWords_len]; decide),l6]
  refine ⟨by decide,by decide,by rw [bookWords_len]; decide,?_⟩
  change bookWords <+: ((entry :: put (put (put (put (put (put (put (put (put (im.code.drop 1) 630 hdrWords) 702 packTail) 995 genCode) 1335 stubCode) 1354 packLast) 1067 packMid) 374 zeroWords) 1185 holeWords) 1272 bookWords) ++ genWords).drop (1272+1)
  apply pre_app
  rw [List.drop_succ_cons]
  exact put_at (by rw [l7]; decide)

theorem hdr_at (len : im.code.length = 5422) : CodeAt (program im pre) 0x19dc hdrWords := by
  have l0' : (im.code.drop 1).length = 5421 := by rw [List.length_drop,len]
  refine ⟨by decide,by decide,by rw [hdrWords_len]; decide,?_⟩
  change hdrWords <+: ((entry :: put (put (put (put (put (put (put (put (put (im.code.drop 1) 630 hdrWords) 702 packTail) 995 genCode) 1335 stubCode) 1354 packLast) 1067 packMid) 374 zeroWords) 1185 holeWords) 1272 bookWords) ++ genWords).drop (630+1)
  apply pre_app
  rw [List.drop_succ_cons]
  exact put_prefix (put_prefix (put_prefix (put_prefix (put_prefix (put_prefix (put_prefix (put_prefix (put_at (by rw [l0']; decide))
    (by rw [hdrWords_len]; decide)) (by rw [hdrWords_len]; decide)) (by rw [hdrWords_len]; decide))
    (by rw [hdrWords_len]; decide)) (by rw [hdrWords_len]; decide)) (by rw [hdrWords_len]; decide))
    (by rw [hdrWords_len]; decide)) (by rw [hdrWords_len]; decide)

theorem program_at (len : im.code.length = 5422)
    (boot : CodeAt (program im pre) 0x5144 embedded) :
    CodeAt (program im pre) 0x1000 [entry] ∧
    Schedule (program im pre) ∧
    CodeAt (program im pre) 0x5368 LzSg.stage := by
  obtain ⟨synth,stage⟩ := Fold91.split_code (a:=synthCode) (b:=LzSg.stage) boot
  rw [Fold91.next,synth_length] at stage
  refine ⟨?_,schedule synth,stage⟩
  apply CodeAt.of_append (pre:=[]) (post:=put (put (put (put (put (put (put (put (put (im.code.drop 1) 630 hdrWords) 702 packTail) 995 genCode) 1335 stubCode) 1354 packLast) 1067 packMid) 374 zeroWords) 1185 holeWords) 1272 bookWords ++ genWords)
  · rfl
  · rfl
  · decide

theorem fgen_at (len : im.code.length = 5422) : CodeAt (program im pre) (BitVec.ofNat 64 (0x1000 + 4 * 5422)) genWords := by
  have hl := program_length (pre := pre) len
  obtain ⟨X, e⟩ : ∃ X, (program im pre).code = X ++ genWords := ⟨_, rfl⟩
  have hX : X.length = 5422 := by rw [e, List.length_append, genWords_len] at hl; omega
  apply CodeAt.of_append (pre:=X) (post:=[]) (by rw [e, List.append_nil])
  · rw [hX]; rfl
  · rw [hX, genWords_len]; decide

private theorem jump {s : MachineState} {p : Word} {d : BitVec 21}
    (hf : fetch im s = some (.base (.JAL .x0 d)))
    (hp : s.pc + signExtend21 d = p) :
    Steps im s 1 1 (s.setPC p) := by
  have hs : ordinaryStep s (.base (.JAL .x0 d)) = some (s.setPC p) := by
    simp [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,MachineState.setReg,hp]
  exact Steps.step hf hs (Steps.refl _)

shrincs_block stub0Block := symRun {} stub0Code 0x24e0#64 2
shrincs_block copyHeadBlock := symRun {} copyHead 0x2500#64 3

theorem tab_words : Lz.natBytes 1184 Lz.sgTabNat = Survive.wordsLE routeTab := by decide +kernel

abbrev copySteps : Nat := 1 + 2 + 3 + 5 * 148 + 1

abbrev setupSteps := NttBoot.bootSteps + synthSteps + LzSg.stageSteps + 12169 + copySteps
abbrev setupCycles := NttBoot.bootCycles + synthSteps + LzSg.stageSteps + 17299 + copySteps

theorem startup {s : MachineState} (len : im.code.length = 5422)
    (boot : CodeAt (program im pre) 0x5144 embedded)
    (driverAt : CodeAt (program im pre) 0x1604 (NttBoot.driver rear))
    (tabAt : CodeAt (program im pre) 0x156c FoldGen.tabCode)
    (np : pre.length = 4896) (full : pre ++ FoldStream.dst = SigWindow.dst)
    (hp : s.pc = 0x1000) (hr0 : s.getReg .x2 = W 0xfff960)
    (empty0 : Blank s) (ld0 : DataAt (LzSg.dataC ++ LzSg.data) 0xfff960 s)
    (hz : ∀ a : Word, 0xff2970 ≤ a.toNat → (a.toNat < 0xfff960 ∨ 0x1000000 ≤ a.toNat) →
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
  obtain ⟨dC, dD⟩ := split_data (b := 0xfffaa0) ld0 (by rw [LzSg.dataC_length]) (by rw [LzSg.dataC_length])
  -- the entry jump and `stub0Code`
  let u00 := s.setPC 0x24e0
  have dec : decodeInstruction entry = some (.base (.JAL .x0 5344#21)) := rfl
  have su00 : Steps (program im pre) s 1 1 u00 :=
    jump ((CodeAt.fetch_at hf 0 entry rfl s hp).trans dec) (by rw [hp];rfl)
  have st0 := symRun_sound stub0Block hs0 u00 rfl (by simp only [stub0Block.res, Result.obligs, Oblig.all])
  let u0 := stub0Block.res.toState u00
  have u0pc : u0.pc = 0x52a0#64 := rfl
  have u0_2 : u0.getReg .x2 = W 0xfffaa0 := by
    rw [show u0.getReg .x2 = s.getReg .x2 + BitVec.ofNat 64 320 from rfl, hr0]; rfl
  have u0mem : ∀ q, u0.getMem q = s.getMem q := fun q =>
    (SymState.memEq_of_nil (st := stub0Block.res.st) rfl u00 _ q).trans MachineState.getMem_setPC
  obtain ⟨f,sf,fp,f2,fd,fm⟩ := FoldGen.sg_fold_run h.foldGlue tabAt u0 u0pc u0_2
    (fun i hi => (u0mem _).trans (dD i hi))
    (fun a lo hi => (u0mem _).trans (hz a (by omega) (.inl (by omega))))
  rw [← FoldGen.sg_fold_bytes] at fd
  have fm' (q : Word) (hq : q.toNat < 0xff3c90 ∨ 0xff4a40 ≤ q.toNat) : f.getMem q = s.getMem q :=
    (fm q hq).trans (u0mem q)
  have hall : DataAt (Lz.natBytes (320 + 1376) Lz.sgNatAll) 0xfff960 f := by
    rw [LzSg.dataAll_eq]
    intro i hi
    rw [List.length_append, LzSg.dataC_length, LzSg.data_length] at hi
    exact (fm' _ (.inr (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega))).trans (ld0 i (by
      rw [List.length_append, LzSg.dataC_length, LzSg.data_length]; exact hi))
  have hgw := fgen_at (pre:=pre) len
  have hhw := hole_at (pre:=pre) len
  have hbw := book_at (pre:=pre) len
  have hgen : CodeAt (program im pre) 0x2288#64 LzSg.gBody := CodeAt.sub hhw 0 32 (by decide)
  have hgx : CodeAt (program im pre) 0x2308#64 LzSg.gExitCode := CodeAt.sub hhw 32 1 (by decide)
  have hk1 : CodeAt (program im pre) 0x230c#64 LzSg.kSetCode := CodeAt.sub hhw 33 5 (by decide)
  have hk2 : CodeAt (program im pre) 0x2320#64 LzSg.kSetJ := CodeAt.sub hhw 38 1 (by decide)
  have hk3 : CodeAt (program im pre) 0x64b8#64 LzSg.kBookCode := CodeAt.sub hgw 0 16 (by decide)
  have hk4 : CodeAt (program im pre) 0x64f8#64 LzSg.kBookJ := CodeAt.sub hgw 16 1 (by decide)
  have hk5 : CodeAt (program im pre) 0x23e4#64 LzSg.kRowCode := CodeAt.sub hbw 0 39 (by decide)
  have hk6 : CodeAt (program im pre) 0x2480#64 LzSg.kEndCode := CodeAt.sub hbw 39 4 (by decide)
  have hkx : CodeAt (program im pre) 0x2490#64 LzSg.kExitCode := CodeAt.sub hbw 43 1 (by decide)
  have hk7 : CodeAt (program im pre) 0x2494#64 LzSg.kLoopJ := CodeAt.sub hbw 44 1 (by decide)
  obtain ⟨u,k,c,hk,hkc,uk,up,ld,lc,lt,um⟩ :=
    LzSg.run hs (CodeAt.sub h.prepare 0 3 (by decide)) hpB hpC hgen hgx hk1 hk2 hk3 hk4 hk5 hk6 hk7 hkx
      SigWindow.dst_len dst_match RankBoot.sgCompact_len comp_match f fp f2 hall fd
      (fun a lo hor => (fm' a (by omega)).trans (hz a lo (by omega)))
  have hk' : k ≤ 90853 := hk
  have hkc' : c ≤ 90853 := hkc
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
  have su : Steps (program im pre) s (1+2+12169+k+3+5*148+1) (1+2+17299+c+3+5*148+1) u3 :=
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
