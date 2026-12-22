-- Modified 2026-12-22 (Yukon, P6d: signer data gap -16 B (idea: stutxo, submission a33b1f98); code len 4481 -> 4447; stubPad holds prepH3; ours).
-- Modified 2026-12-22 (Yukon, P6c: shared Starts/PRF/desc/packet/strip/pack/memcpy routines; prepareCode[182..271] relocated into freed holes; ours): runtime 4481 words, `stubCode` calls shared `memcpySub` at `0x1410`, `bR1` relocated to `0x42bc`, `bMLQuot_at` at `0x1c04`.
-- Modified 2026-12-22 (Yukon, P6a / S-MERKLE-HASH + S-ROUTE-WALK-CHILD + S-C18-WALK-POST + S-MOD91: shared Merkle hash, child-pair calc, C18/Select batchBuild hoist, caller prep, and mod91; prepareCode tail relocated into freed holes; ours): runtime 4570 words, `bR2` relocated to `0x4b78`.
-- Modified 2026-12-21 (Yukon, P5f / S-ROW-STAGE harvest: Row.body 110w holes filled with remaining ownerCode and prepareCode tail; ours): runtime 4662 words.
-- Modified 2026-12-21 (Yukon, P5a / S-MOD-SELECT + S-TWINS-16W: shared 20w/13w modular slot indexer, shared Walk/C18 publishCode, and shared 16w twins unpack; ownerCode tail relocated into freed holes; ours): runtime 4770 words.
-- Modified 2026-12-21 (Yukon, P4b / S-FOLD-BANK + S-PREP-C1-ADD: shared Compact.bank walk loops and RvsPrepare bRLBody calling CODE_hout_node_c1; ownerCode tail relocated into freed holes; ours): runtime 4854 words.
-- Modified 2026-12-21 (Yukon, P4a / S-CASH-WALK: shared Walk pairCode and eighth/quarter/halfCode inside cashWords; CODE_run_chain and ownerNl4 moved into freed cashWords hole and bEXJ dropped; ours): runtime 4925 words.
-- Modified 2026-12-21 (Yukon, P2: S4a + S4b + F+ Carry.index + OD + NODE-IN-HOLE @ 0x3924 + bEX-IN-HOLE1 @ 0x4d1c; idea S4a/S4b: RKursatV submission 89350212, OD: RKursatV submission 9801fd29, F+/NODE-IN-HOLE/bEX-IN-HOLE1: ours): runtime 4975 words.
-- Modified 2026-12-21 (Yukon, P2a / S4a: shared sparse-tree layer driver front and scatter; twins tail, walk block and twins[0..19] moved to 0x3888; idea: RKursatV, submission 89350212): runtime 5069 words.
-- Modified 2026-12-21 (Yukon, Z1: move twins word 19 (`bne`) + jump into `prepareCode[421..422]` at `0x59bc..0x59c0`, zero relink; ours): runtime 5106 words.
-- Modified 2026-12-21 (Yukon, P1a: shared 3-copy mul-add-reduce body in prepareCode and twins[20..80] relocated to 0x57f8; idea: RKursatV, submission 304c8fa6): runtime 5107 words.
-- Yukon, C18: the signer's fallback calls the lazy walk's pieces (idea: RKursatV, submission 979dcf0d, change 18); the signer relinked -368 B (ours)
-- Modified 2026-12-20 (Yukon, R3B: site 1's unrolled init calls the shared init; the shared init's stores as a loop; the signer relinked -116 B; ours)
-- Modified 2026-12-20 (Yukon, R3A: dead/no-op words removed (C: decoder words 51..57; parent; D) and the signer relinked -72 B; ours)
-- Modified 2026-12-20 (Yukon, F1: signer fallback cut 1, the signer's schedule becomes a copy of the keygen's `scheduleK` (K schedule proofs restored from our U2 tree; xori fold in the copy, xori idea: gunjoh001, submission 9261ebb4) and the signer is relinked -180 B; ours)
-- Modified 2026-12-20 (Yukon, R-w2+: image-end block moved into code holes as jal hops): runtime 5351 words.
-- Modified 2026-12-20 (Yukon, XO: the signer's slot pair `xori x7,x7,4; add x6,x6,x7` becomes `xori x6,x28,4` at its 6 sites (SrRead.indexCode 14 -> 13 words) and the signer is relinked; idea: gunjoh001, submission 9261ebb4 (peephole), relink ours)
-- Modified 2026-12-19 (Yukon, SR: mechanical signer relink, 3 dead nop words dropped from the signer image and every jump and code address across them re-encoded; ours)
-- Modified 2026-12-19 (Yukon, KGP: keygen swap to the VM-hosted keygen S54Kg; idea/code: hashsmasher420, submission 3d223292 (VM keygen)): FoldGen.lean (keygen glue) is gone; `FoldGen.tabCode` comes from VdpInstall.
-- Modified 2026-12-19 (Yukon, T1: the signer's twins tail moves into the 3 pad words of the setup/carry slot at 0x6238; idea: Sikloon-btc, submission dc66725b): runtime 5370 words.
-- Modified 2026-12-19 (Yukon, S-Wb: the signer's walk words freed by S-Wa are cashed: the grid block, Lz.bT and Lz.rtCode move into the hole at 0x27dc, the twins slide down, the image end moves down 312 bytes; ours)
-- Modified 2026-12-19 (Yukon, S-Lc: the signer's freed leaf words are cashed whole, 306 words move into the 306-word hole and the image end moves down 1,224 bytes; ours)
-- Modified 2026-12-19 (Yukon, RT: the route table decoded from a byte-per-entry stream (176 bytes) by a 20-word decoder at the signer image end instead of the LZ third pass): the stored segment is 1568 bytes at 0xfff9e0; `startup` takes the decoder; runtime 5757 words
-- Modified 2026-12-19 (Yukon, RN: the guard chain calls ownerCode's `CODE_hout_node_c1` at 0x6144; its old copy at 0x23e4 holds the books generator's start (`Lz.bH`); idea: RKursatV, submission 0ba8e4cd (#12); routine survey: unit P1): the hole `[0x23e4, 0x2460)` takes `seg5aH` (`Lz.bH` then `hlpSeg5a`); `startup` takes `bT` (0x6990); runtime 5737 words.
-- Modified 2026-12-19 (Yukon, R-b1: the books generator derives each record's head and Hd from the layer header; idea: RKursatV, submission 0ba8e4cd): `startup` takes `bP` (0x3ebc) and `bL` (0x6990); runtime 5748 words.
-- Modified 2026-12-19 (Yukon, R-b1: the books generator derives each record's head and Hd from the layer header; idea: RKursatV, submission 0ba8e4cd): the stored segment is 1712 bytes at 0xfff9e0 (old part 1392 at 0xfffa90).
-- Modified 2026-12-19 (Yukon, R-w1: the twins pick moves into the twins free words at 0x2680; idea: Yukon K5, hole: unit W): runtime 5732 words.
-- Modified 2026-12-19 (Yukon, R-f2: the decoder tail and the books generator's end check move into the twins free words at 0x2624 (plan: unit K5; hole: unit W)): `startup` takes `bEnd` at 0x266c; the runtime is 5750 words.
-- Modified 2026-12-19 (Yukon, R-h2: the books generator in prepare's free words; idea: Yukon K5, holes: unit P1): `startup` takes the three pieces; the runtime is 5750 words.
-- Modified 2026-12-18 (Yukon, R-b0: the search books generated at start-up): `startup` takes the books generator at 0x6a20 (`bgen`) for `LzSg.run`; the runtime is 5815 words; the stored segment is 1872 bytes at 0xfff8b0 (old part 1552 at 0xfff9f0).
-- Modified 2026-12-19 (Yukon, R-s2: the signer's rank words 9..20 move into the top copy's spare words at 0x31dc; idea: Yukon K5, layout survey: unit W): runtime 5768 words.
-- Modified 2026-12-19 (Yukon, R-s: the top search's program copy jumps to the shared one; the paths head moves into its words; idea: Yukon K5): runtime 5778 words.
-- Modified 2026-12-18 (Yukon, R-p2: the paths block's words from 15 on move into the free walk words at 0x6288 (freed by R-p1; option B)): the runtime is 5794 words.
-- Modified 2026-12-19 (Yukon, R-g3: paths words 61..65 in the batch slot's free words at 0x1d00): signer 5 words shorter (total 43138).
-- Modified 2026-12-19 (Yukon, R-g2: paths words 66..75 in the last 11 spare walk words at 0x2308): signer 10 words shorter (total 43158).
-- Modified 2026-12-19 (Yukon, R-g: the paths copy loop in the freed sort copy's last words at 0x1ac8): signer 12 words shorter (total 43198).
-- Modified 2026-12-18 (Yukon, R-f: the F rows generated at start-up; idea: RKursatV, submission 9f8877ef): a `put` writes `LzSg.genCode` over free runtime words at 0x2288 (a new hole; `gen_at`); the stored segment is 2432 bytes at 0xfff680; `sg_fold_run` reads its descriptors at 0xfff7c0.
-- Modified 2026-12-18 (Yukon, R-e: one walk copy, chains block in the lower search's old walk words; idea: RKursatV, submission 9f8877ef): signer 26188 bytes, total 43841 (92 words fewer).
-- Modified 2026-12-18 (Yukon, R-d header part: the header block moves into the freed third `CODE_sort` copy at 0x3dc4; idea: iwantaname21, submission b2b61243; extended by Yukon): the runtime is 5959 words (the header block moved into `orderCode`'s freed sorter words at 0x3dc4).
-- Modified 2026-12-18 (Yukon, R-b: packer and header tail in the freed `CODE_sort` copy at 0x19dc; idea: iwantaname21, submission b2b61243): a `put` writes `hlpPackStub` (the header's tail stub and the packer) at 0x19dc (`packStub_at`); the runtime is 5959 words.
-- Modified 2026-12-18 (Yukon, R-a: one CODE_sort, the calls go to the selector's copy at 0x3560; idea: iwantaname21, submission b2b61243): a hole (0x19dc, 0x1afc) (the freed copy of `CODE_sort`).
-- Modified 2026-12-18 (Yukon, X9: packer stage 3 dispatch in dead runtime words at 0x15ec and 0x25f8; packer pieces: iwantaname21, submission 733dc9e1): a hole (0x15ec, 0x1604); `put`s write `hlpDispA` at 0x15ec and `hlpDispB` at 0x25f8 (`dispA_at`, `dispB_at`); the runtime is 5959 words.
-- Modified 2026-12-18 (Yukon, X7b: packer stage 3 setup and slot loop in dead runtime words at 0x1afc; packer pieces: iwantaname21, submission 733dc9e1): `hlpSeg45` is 82 words; the runtime is 5959 words.
-- Modified 2026-12-18 (Yukon, X7: packer stage 4 in dead runtime words at 0x1afc; packer pieces: iwantaname21, submission 733dc9e1): a hole (0x1afc, 0x1c48); a `put` writes `hlpSeg45` there (`seg45_at`); the runtime is 5959 words.
-- Modified 2026-12-18 (Yukon, X4b: packer `seg5` in two pieces in dead runtime words at 0x2414 and 0x25d8; packer-tail move: Sikloon-btc, submission f21e2a3d): a third hole (0x2414, 0x2460); `put`s write `hlpSeg5a` at 0x2414 and `hlpSeg5b` at 0x25d8 (`seg5a_at`, `seg5b_at`); the runtime is 5959 words.
-- Modified 2026-12-18 (Yukon, X4a: packer `seg6` in dead runtime words at 0x2550; packer-tail move: Sikloon-btc, submission f21e2a3d): the second hole is (0x24e0, 0x260c); a fourth `put` writes `hlpSeg6` at 0x2550 (`seg6_at`); the runtime is 5959 words.
-- Modified 2026-12-18 (Yukon, X3: packer callees in the conversion pad): the runtime is 5959 words.
-- Modified 2026-12-18 (Yukon, S1: R1's start-up words in dead runtime words): R1's 17 start-up words (`stubCode`) are written over dead runtime words at 0x20b0 (the first hole grows to [0x1f90, 0x20f4), the rest of the same unreachable run up to ULoop's `restPC`) instead of being appended at 0x71cc; the entry word, the glue jump and the jump back are re-encoded; the program keeps the runtime's 6,259 words; idea: hashsmasher420, submission dff842df (PR 1017).
-- Modified 2026-12-18 (Yukon, R1: packer route table): the entry word jumps to 17 start-up words appended after the runtime (`stubCode`): `sp` past the route-table stream, the second pass's loop call and the third pass (LzSg), then the copy of the 148 route words from 0xff5000 to 0xfdf000 (`copy_run`, the move loop of `Survive.Release`) and the jump back to 0x51b8; the stored segment is `dataC ++ data`; `startup` also gives `RouteTabAt` and writes only [0xfdf000, 2^24).
-- Modified 2026-12-18 (Yukon, merge M: hashsmasher420's gen-in-holes from PR 1017 (submission dff842df) on ty-perbole's PR 1016 (1faf5c68)): the rank generator loop with its jump back (`loopCode`, 72 words) and RKursatV's `FoldGen.tabCode` (28 words) are written over dead runtime words at 0x1f90 and 0x24e0 (`put`, `holes`, `clear`) instead of being appended at 0x74cc/0x75ec; the runtime keeps PR 1016's 6,451 words, so the signer image is 6,451 words (28,204 bytes).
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
import ShrincsGolfCandidate.Match.Machine.VdpInstall
import ShrincsGolfCandidate.Match.Machine.TreeAll
import ShrincsGolfCandidate.Match.Machine.WotsDpRows
import ShrincsGolfCandidate.Match.Machine.MulAddCode

/-! # The signer's fold tables from RKursatV's table generator (Yukon, PR 1006 signer)

The glue at `0x4fc4` (`DpBoot.glueCode`, reached by the entry jump) runs `FoldGen.tabCode`
(RKursatV, public PR 998, submission 61aa268a), placed in dead runtime words at `0x24e0`, twice: the odd table
(43 cells a row, modulus 7, descriptors `descOdd`) at `0xff3c90` and the even table (54 cells,
modulus 6, `descEven`) after it.  The 18 descriptor halfwords are the first 36 bytes of the
signer's data segment at `0xfffaa0`, read through `sp`; `sp` ends at the packed stream. -/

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
shrincs_block sgG1Block := symRun {} sgG1Code 0x4fc4#64 6
shrincs_block sgG2Block := symRun {} sgG2Code 0x4fe0#64 2

private theorem sgJump {im : Image} {s : MachineState} {p : Word} {d : BitVec 21}
    (hf : fetch im s = some (.base (.JAL .x0 d))) (hp : s.pc + signExtend21 d = p) :
    Steps im s 1 1 (s.setPC p) := by
  have hs : ordinaryStep s (.base (.JAL .x0 d)) = some (s.setPC p) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, MachineState.setReg, hp]
  exact Steps.step hf hs (Steps.refl _)

theorem sg_fold_run {im : Image} (hg : CodeAt im 0x4fc4#64 DpBoot.glueCode)
    (hT : CodeAt im 0x24e0#64 tabCode)
    (s : MachineState) (hpc : s.pc = 0x4fc4#64) (hx2 : s.getReg .x2 = W 0xfffaa0)
    (hD : DataAt LzSg.data 0xfffaa0 s)
    (hz : ∀ k : Word, 0xff3c90 ≤ k.toNat → k.toNat < 0xff4a40 → s.getMem k = 0#64) :
    ∃ t, Steps im s 12169 17299 t ∧ t.pc = 0x5080#64 ∧ t.getReg .x2 = W 0xfffac4 ∧
      DataAt (paddedFoldTable (row91 1) ++ paddedFoldTable (row91 0)) 0xff3c90 t ∧
      (∀ k : Word, (k.toNat < 0xff3c90 ∨ 0xff4a40 ≤ k.toNat) → t.getMem k = s.getMem k) := by
  have hmem : MEMORY_BYTES = 2 ^ 24 := rfl
  have hlen : LzSg.data.length = 1376 := LzSg.data_length
  have lenO : (tabCells 7 43 descOdd).length = 388 := by rw [tabCells_length _ _ _ (by decide)]; rfl
  have lenE : (tabCells 6 54 descEven).length = 487 := by rw [tabCells_length _ _ _ (by decide)]; rfl
  have hc1 : CodeAt im 0x4fc4#64 sgG1Code := CodeAt.sub hg 0 6 (by decide)
  have st1 := symRun_sound sgG1Block hc1 s hpc (by simp only [sgG1Block.res, Result.obligs, Oblig.all])
  let u1 := sgG1Block.res.toState s
  have hu1_pc : u1.pc = 0x4fdc#64 := rfl
  have hu1_mem : ∀ a, u1.getMem a = s.getMem a := SymState.memEq_of_nil (st := sgG1Block.res.st) rfl s _
  have hu1_2 : u1.getReg .x2 = W 0xfffaa0 := hx2
  have hu1_10 : u1.getReg .x10 = W 0xff3c90 := rfl
  have hu1_12 : u1.getReg .x12 = W 42 := rfl
  have hu1_13 : u1.getReg .x13 = W 7 := rfl
  have hu1_30 : u1.getReg .x30 = W 32768 := rfl
  have hu1_31 : u1.getReg .x31 = W 72 := rfl
  have hf1 : fetch im u1 = some (.base (.JAL .x1 2086148#21)) := by
    rw [CodeAt.fetch_at hg 6 0xd04fd0ef#32 rfl u1 (by rw [hu1_pc]; rfl)]; rfl
  have hj1 := BootNtt.Steps.of_jal_reg hf1
  let u2 := (u1.setReg .x1 (u1.pc + 4#64)).setPC (u1.pc + signExtend21 2086148#21)
  have hu2_pc : u2.pc = 0x24e0#64 := by show u1.pc + signExtend21 2086148#21 = _; rw [hu1_pc]; rfl
  have hu2_reg : ∀ x, x ≠ .x1 → u2.getReg x = u1.getReg x := fun x hx => by
    simp only [u2, MachineState.getReg_setPC]; exact MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hx)
  have hu2_ra : u2.getReg .x1 = 0x4fe0#64 := by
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
  have hu3_pc' : u3.pc = 0x4fe0#64 := by rw [hu3_pc, hu2_ra]; rfl
  have hc2 : CodeAt im 0x4fe0#64 sgG2Code := CodeAt.sub hg 7 2 (by decide)
  have st2 := symRun_sound sgG2Block hc2 u3 hu3_pc' (by simp only [sgG2Block.res, Result.obligs, Oblig.all])
  let u4 := sgG2Block.res.toState u3
  have hu4_pc : u4.pc = 0x4fe8#64 := rfl
  have hu4_mem : ∀ a, u4.getMem a = u3.getMem a := SymState.memEq_of_nil (st := sgG2Block.res.st) rfl u3 _
  have hu4_2 : u4.getReg .x2 = W 0xfffab2 := hu3_2
  have hu4_10 : u4.getReg .x10 = W 0xff42a0 := hu3_10
  have hu4_12 : u4.getReg .x12 = W 53 := rfl
  have hu4_13 : u4.getReg .x13 = W 6 := rfl
  have hu4_30 : u4.getReg .x30 = W 32768 :=
    (hu3_pres .x30 (by decide)).trans ((hu2_reg .x30 (by decide)).trans hu1_30)
  have hu4_31 : u4.getReg .x31 = W 72 :=
    (hu3_pres .x31 (by decide)).trans ((hu2_reg .x31 (by decide)).trans hu1_31)
  have hf2 : fetch im u4 = some (.base (.JAL .x1 2086136#21)) := by
    rw [CodeAt.fetch_at hg 9 0xcf8fd0ef#32 rfl u4 (by rw [hu4_pc]; rfl)]; rfl
  have hj2 := BootNtt.Steps.of_jal_reg hf2
  let u5 := (u4.setReg .x1 (u4.pc + 4#64)).setPC (u4.pc + signExtend21 2086136#21)
  have hu5_pc : u5.pc = 0x24e0#64 := by show u4.pc + signExtend21 2086136#21 = _; rw [hu4_pc]; rfl
  have hu5_reg : ∀ x, x ≠ .x1 → u5.getReg x = u4.getReg x := fun x hx => by
    simp only [u5, MachineState.getReg_setPC]; exact MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hx)
  have hu5_ra : u5.getReg .x1 = 0x4fec#64 := by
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
  have hu6_pc' : u6.pc = 0x4fec#64 := by rw [hu6_pc, hu5_ra]; rfl
  have hf3 : fetch im u6 = some (.base (.JAL .x0 148#21)) := by
    rw [CodeAt.fetch_at hg 10 0x0940006f#32 rfl u6 (by rw [hu6_pc']; rfl)]; rfl
  have hj3 : Steps im u6 1 1 (u6.setPC 0x5080#64) := sgJump hf3 (by rw [hu6_pc']; rfl)
  have hm6 : ∀ k, (u6.setPC 0x5080#64).getMem k = u6.getMem k := fun _ => MachineState.getMem_setPC
  have cellsO : ∀ g < (tabCells 7 43 descOdd).length,
      w32 (u6.setPC 0x5080#64) (0xff3c90 + 4 * g) = (tabCells 7 43 descOdd).getD g 0 := by
    intro g hg
    rw [lenO] at hg
    rw [w32_congr hm6, hw6.out (0xff3c90 + 4 * g) (by omega) (by omega) (Or.inl (by omega)),
      w32_congr hu5_mem, hw3.cells g (by rw [lenO]; exact hg)]
  have cellsE : ∀ g < (tabCells 6 54 descEven ++ [0]).length,
      w32 (u6.setPC 0x5080#64) (0xff42a0 + 4 * g) = (tabCells 6 54 descEven ++ [0]).getD g 0 := by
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
  have dO : DataAt (paddedFoldTable (row91 1)) 0xff3c90 (u6.setPC 0x5080#64) := by
    rw [← tabWords_odd1]
    exact dataAt_of_cells cellsO (by decide) (by rw [lenO]; decide)
  have dE : DataAt (paddedFoldTable (row91 0)) 0xff42a0 (u6.setPC 0x5080#64) := by
    rw [← tabWords_even]
    exact dataAt_of_cells cellsE (by decide) (by rw [List.length_append, lenE]; decide)
  have lpO : (paddedFoldTable (row91 1)).length = 1552 := by
    rw [← tabWords_odd1, wordsLE_length', pairWords_length, lenO] <;> rfl
  refine ⟨u6.setPC 0x5080#64, Steps.of_eq ((((((st1.trans hj1).trans hr3).trans st2).trans hj2).trans hr6).trans hj3)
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

/-- The entry word: the jump to R1's start-up words at `0x20b0` (Yukon S1). -/
def entry := 0x0b00106f#32
def rear := 0xcf1ff06f#32

def embedded := synthCode ++ LzSg.stage
theorem embedded_length : embedded.length = 170 := by
  rw [embedded,List.length_append,synth_length,LzSg.stage_length]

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

def backJump := 0x7450206f#32

/-- The 71 loop words of PR 996's rank generator and the jump back to its final word at 0x4ff0,
written over dead runtime words at 0x1f90 (`holes`); RKursatV's table generator sits at 0x24e0. -/
def loopCode : List (BitVec 32) := RankBoot.CwGen.sl 13 71 ++ [backJump]

theorem loopCode_len : loopCode.length = 72 := rfl

/-- Yukon RN (idea: RKursatV, submission 0ba8e4cd (#12); routine survey: unit P1): the guard words' copy of `CODE_hout_node_c1` at 0x23e4 is free
(the chain calls ownerCode's copy at 0x5e40); the books generator's start `Lz.bH` goes there, before `hlpSeg5a`. -/
def seg5aH : List (BitVec 32) := Lz.bH ++ ShrincsGolfCandidate.S2769.Machine.hlpSeg5a

theorem seg5aH_length : seg5aH.length = 30 := rfl

/-- Dead runtime words reused for the generators: `[0x1f90, 0x20f4)` (the unreachable
batch lookup/fresh code of `Sr.UO.signPost` up to `restPC`) takes `loopCode` and (Yukon S1) R1's `stubCode` at 0x20b0, `[0x24e0, 0x2550)` (part of the
unreachable `Left.driver`/`Left.markCode`, up to 0x260c since Yukon X4a) takes RKursatV's `FoldGen.tabCode` and
(Yukon X4a; packer-tail move: Sikloon-btc, submission f21e2a3d) the packer's `hlpSeg6` at 0x2550 and (Yukon X4b) `hlpSeg5b` at 0x25d8; `[0x2414, 0x2460)` (the dead `pickCode` words,
Yukon X4b) takes the packer's `hlpSeg5a`; `[0x1afc, 0x1c48)` (the unreachable `fallbackScan` code of `Sr.UO`, Yukon X7;
packer pieces: iwantaname21, submission 733dc9e1) and (Yukon X9) `[0x15ec, 0x1604)` (six NOPs after the conversion stubs; packer pieces: iwantaname21,
submission 733dc9e1) take stage 3's dispatch (`hlpDispA`; `hlpDispB` at 0x25f8); 0x1afc takes the packer's stage 4 (`hlpSeg45`; Yukon R-a: `[0x19dc, 0x1afc)`, the second copy of `CODE_sort`, is free
since the search and the twins check call the selector's copy at 0x3500; since Yukon X7b with stage 3's setup and slot loop first). -/
def holes : List (Nat × Nat) := [(0x15ec, 0x1604), (0x19dc, 0x1afc), (0x1afc, 0x1c48), (0x1f90, 0x20f4), (0x2288, 0x2308), (0x23e4, 0x2460), (0x24e0, 0x260c)]

/-- Yukon R-f (idea: RKursatV, submission 9f8877ef): `[0x2288, 0x2308)` (free words) takes the F-row generator `LzSg.genCode`.
A block of `n` words at `a` lies after the entry word and outside the holes. -/
def clear (a n : Nat) : Bool :=
  decide (0x1004 ≤ a) && holes.all fun h => decide (a + 4 * n ≤ h.1) || decide (h.2 ≤ a)

/-- Yukon R1, at 0x20b0 (Yukon S1): `sp += 320` (past the route-table stream) and the jump to the
fold glue at 0x4fc4. -/
def stub0Code : List (BitVec 32) := [0x0b010113#32, 0x7110206f#32]
def copyHead : List (BitVec 32) := [0x00fdf5b7#32, 0x00ff5537#32, 0x4a050613#32]
def copyCallCode : List (BitVec 32) := [0xb34ff0ef#32]
def backCode : List (BitVec 32) := [0x5fd0206f#32]
def stubPad : List (BitVec 32) := [0x01176733#32, 0x0395d893#32, 0x01176733#32, 0xb38ff06f#32]

/-! Yukon R1: the start-up copy of the route table (the move loop of `Survive.Release`, copied here
because the start-up proofs come before it in the import order). -/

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

/-- R1's start-up words (Yukon R1 + P6c), written over dead runtime words at 0x20b0 (Yukon S1): 17 words. -/
def stubCode : List (BitVec 32) :=
  stub0Code ++ LzSg.passBCode ++ LzSg.passCCode ++ copyHead ++ copyCallCode ++ backCode ++ stubPad

theorem stubCode_len : stubCode.length = 17 := rfl

/-- The runtime with its entry word replaced and the two generators and R1's start-up words (Yukon S1)
written over dead words. -/
def program (im : Image) (_pre : List Byte) : Image :=
  ⟨entry :: put (put (put (put (put (put (put (put (put (put (put (im.code.drop 1) 995 loopCode) 1067 stubCode) 1335 FoldGen.tabCode) 1363 ShrincsGolfCandidate.S2769.Machine.hlpSeg6) 1272 seg5aH) 1397 ShrincsGolfCandidate.S2769.Machine.hlpSeg5b) 702 ShrincsGolfCandidate.S2769.Machine.hlpSeg45) 378 ShrincsGolfCandidate.S2769.Machine.hlpDispA) 1405 ShrincsGolfCandidate.S2769.Machine.hlpDispB) 630 ShrincsGolfCandidate.S2769.Machine.hlpPackStub) 1185 LzSg.genCode,LzSg.dataC ++ LzSg.data⟩

variable {im : Image} {pre : List Byte}

theorem code_at {p : Word} {ws : List (BitVec 32)}
    (hc : CodeAt im p ws) (lo : clear p.toNat ws.length = true) : CodeAt (program im pre) p ws := by
  obtain ⟨l,al,last,pref⟩ := hc
  refine ⟨l,al,last,?_⟩
  simp [clear,holes] at lo
  let j := (p.toNat-0x1000)/4
  have e : (p.toNat-0x1000)/4 = (j-1)+1 := by unfold j; omega
  change ws <+: (entry :: put (put (put (put (put (put (put (put (put (put (put (im.code.drop 1) 995 loopCode) 1067 stubCode) 1335 FoldGen.tabCode) 1363 ShrincsGolfCandidate.S2769.Machine.hlpSeg6) 1272 seg5aH) 1397 ShrincsGolfCandidate.S2769.Machine.hlpSeg5b) 702 ShrincsGolfCandidate.S2769.Machine.hlpSeg45) 378 ShrincsGolfCandidate.S2769.Machine.hlpDispA) 1405 ShrincsGolfCandidate.S2769.Machine.hlpDispB) 630 ShrincsGolfCandidate.S2769.Machine.hlpPackStub) 1185 LzSg.genCode).drop _
  rw [e,List.drop_succ_cons]
  have pref' : ws <+: (im.code.drop 1).drop (j-1) := by
    rw [List.drop_drop,show 1+(j-1) = (p.toNat-0x1000)/4 by unfold j; omega]; exact pref
  refine put_prefix (put_prefix (put_prefix (put_prefix (put_prefix (put_prefix (put_prefix (put_prefix (put_prefix (put_prefix (put_prefix pref' ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_
  · rw [loopCode_len]; unfold j; omega
  · rw [stubCode_len]; unfold j; omega
  · rw [FoldGen.tabCode_length]; unfold j; omega
  · rw [ShrincsGolfCandidate.S2769.Machine.hlpSeg6_length]; unfold j; omega
  · rw [seg5aH_length]; unfold j; omega
  · rw [ShrincsGolfCandidate.S2769.Machine.hlpSeg5b_length]; unfold j; omega
  · rw [ShrincsGolfCandidate.S2769.Machine.hlpSeg45_length]; unfold j; omega
  · rw [ShrincsGolfCandidate.S2769.Machine.hlpDispA_length]; unfold j; omega
  · rw [ShrincsGolfCandidate.S2769.Machine.hlpDispB_length]; unfold j; omega
  · rw [ShrincsGolfCandidate.S2769.Machine.hlpPackStub_length]; unfold j; omega
  · rw [LzSg.genCode_length]; unfold j; omega

theorem clear_of_ge {a : Nat} (n : Nat) (h : 0x260c ≤ a) : clear a n = true := by
  simp [clear,holes]; omega

private theorem len0 (len : im.code.length = 4447) : (im.code.drop 1).length = 4446 := by
  rw [List.length_drop,len]

private theorem len1 (len : im.code.length = 4447) : (put (im.code.drop 1) 995 loopCode).length = 4446 := by
  rw [put_length (by rw [len0 len,loopCode_len]; decide),len0 len]

private theorem len2 (len : im.code.length = 4447) :
    (put (put (im.code.drop 1) 995 loopCode) 1067 stubCode).length = 4446 := by
  rw [put_length (by rw [len1 len,stubCode_len]; decide),len1 len]

private theorem len3 (len : im.code.length = 4447) :
    (put (put (put (im.code.drop 1) 995 loopCode) 1067 stubCode) 1335 FoldGen.tabCode).length = 4446 := by
  rw [put_length (by rw [len2 len,FoldGen.tabCode_length]; decide),len2 len]

private theorem len4 (len : im.code.length = 4447) :
    (put (put (put (put (im.code.drop 1) 995 loopCode) 1067 stubCode) 1335 FoldGen.tabCode) 1363 ShrincsGolfCandidate.S2769.Machine.hlpSeg6).length = 4446 := by
  rw [put_length (by rw [len3 len,ShrincsGolfCandidate.S2769.Machine.hlpSeg6_length]; decide),len3 len]

private theorem len5 (len : im.code.length = 4447) :
    (put (put (put (put (put (im.code.drop 1) 995 loopCode) 1067 stubCode) 1335 FoldGen.tabCode) 1363 ShrincsGolfCandidate.S2769.Machine.hlpSeg6) 1272 seg5aH).length = 4446 := by
  rw [put_length (by rw [len4 len,seg5aH_length]; decide),len4 len]

private theorem len6 (len : im.code.length = 4447) :
    (put (put (put (put (put (put (im.code.drop 1) 995 loopCode) 1067 stubCode) 1335 FoldGen.tabCode) 1363 ShrincsGolfCandidate.S2769.Machine.hlpSeg6) 1272 seg5aH) 1397 ShrincsGolfCandidate.S2769.Machine.hlpSeg5b).length = 4446 := by
  rw [put_length (by rw [len5 len,ShrincsGolfCandidate.S2769.Machine.hlpSeg5b_length]; decide),len5 len]

private theorem len7 (len : im.code.length = 4447) :
    (put (put (put (put (put (put (put (im.code.drop 1) 995 loopCode) 1067 stubCode) 1335 FoldGen.tabCode) 1363 ShrincsGolfCandidate.S2769.Machine.hlpSeg6) 1272 seg5aH) 1397 ShrincsGolfCandidate.S2769.Machine.hlpSeg5b) 702 ShrincsGolfCandidate.S2769.Machine.hlpSeg45).length = 4446 := by
  rw [put_length (by rw [len6 len,ShrincsGolfCandidate.S2769.Machine.hlpSeg45_length]; decide),len6 len]

private theorem len8 (len : im.code.length = 4447) :
    (put (put (put (put (put (put (put (put (im.code.drop 1) 995 loopCode) 1067 stubCode) 1335 FoldGen.tabCode) 1363 ShrincsGolfCandidate.S2769.Machine.hlpSeg6) 1272 seg5aH) 1397 ShrincsGolfCandidate.S2769.Machine.hlpSeg5b) 702 ShrincsGolfCandidate.S2769.Machine.hlpSeg45) 378 ShrincsGolfCandidate.S2769.Machine.hlpDispA).length = 4446 := by
  rw [put_length (by rw [len7 len,ShrincsGolfCandidate.S2769.Machine.hlpDispA_length]; decide),len7 len]

private theorem len9 (len : im.code.length = 4447) :
    (put (put (put (put (put (put (put (put (put (im.code.drop 1) 995 loopCode) 1067 stubCode) 1335 FoldGen.tabCode) 1363 ShrincsGolfCandidate.S2769.Machine.hlpSeg6) 1272 seg5aH) 1397 ShrincsGolfCandidate.S2769.Machine.hlpSeg5b) 702 ShrincsGolfCandidate.S2769.Machine.hlpSeg45) 378 ShrincsGolfCandidate.S2769.Machine.hlpDispA) 1405 ShrincsGolfCandidate.S2769.Machine.hlpDispB).length = 4446 := by
  rw [put_length (by rw [len8 len,ShrincsGolfCandidate.S2769.Machine.hlpDispB_length]; decide),len8 len]

private theorem len10 (len : im.code.length = 4447) :
    (put (put (put (put (put (put (put (put (put (put (im.code.drop 1) 995 loopCode) 1067 stubCode) 1335 FoldGen.tabCode) 1363 ShrincsGolfCandidate.S2769.Machine.hlpSeg6) 1272 seg5aH) 1397 ShrincsGolfCandidate.S2769.Machine.hlpSeg5b) 702 ShrincsGolfCandidate.S2769.Machine.hlpSeg45) 378 ShrincsGolfCandidate.S2769.Machine.hlpDispA) 1405 ShrincsGolfCandidate.S2769.Machine.hlpDispB) 630 ShrincsGolfCandidate.S2769.Machine.hlpPackStub).length = 4446 := by
  rw [put_length (by rw [len9 len,ShrincsGolfCandidate.S2769.Machine.hlpPackStub_length]; decide),len9 len]

theorem program_length (len : im.code.length = 4447) :
    (program im pre).code.length = 4447 := by
  show (entry :: put (put (put (put (put (put (put (put (put (put (put (im.code.drop 1) 995 loopCode) 1067 stubCode) 1335 FoldGen.tabCode) 1363 ShrincsGolfCandidate.S2769.Machine.hlpSeg6) 1272 seg5aH) 1397 ShrincsGolfCandidate.S2769.Machine.hlpSeg5b) 702 ShrincsGolfCandidate.S2769.Machine.hlpSeg45) 378 ShrincsGolfCandidate.S2769.Machine.hlpDispA) 1405 ShrincsGolfCandidate.S2769.Machine.hlpDispB) 630 ShrincsGolfCandidate.S2769.Machine.hlpPackStub) 1185 LzSg.genCode).length = 4447
  rw [List.length_cons,put_length (by rw [len10 len,LzSg.genCode_length]; decide),len10 len]

theorem loop_at (len : im.code.length = 4447) : CodeAt (program im pre) 0x1f90 loopCode := by
  refine ⟨by decide,by decide,by rw [loopCode_len]; decide,?_⟩
  change loopCode <+: (entry :: put (put (put (put (put (put (put (put (put (put (put (im.code.drop 1) 995 loopCode) 1067 stubCode) 1335 FoldGen.tabCode) 1363 ShrincsGolfCandidate.S2769.Machine.hlpSeg6) 1272 seg5aH) 1397 ShrincsGolfCandidate.S2769.Machine.hlpSeg5b) 702 ShrincsGolfCandidate.S2769.Machine.hlpSeg45) 378 ShrincsGolfCandidate.S2769.Machine.hlpDispA) 1405 ShrincsGolfCandidate.S2769.Machine.hlpDispB) 630 ShrincsGolfCandidate.S2769.Machine.hlpPackStub) 1185 LzSg.genCode).drop (995+1)
  rw [List.drop_succ_cons]
  exact put_prefix (put_prefix (put_prefix (put_prefix (put_prefix (put_prefix (put_prefix (put_prefix (put_prefix (put_prefix (put_at (by rw [len0 len]; decide)) (.inl (by rw [loopCode_len] <;> decide)))
    (.inl (by rw [loopCode_len] <;> decide))) (.inl (by rw [loopCode_len] <;> decide)))
    (.inl (by rw [loopCode_len] <;> decide))) (.inl (by rw [loopCode_len] <;> decide)))
    (.inr (by rw [ShrincsGolfCandidate.S2769.Machine.hlpSeg45_length] <;> decide)))
    (.inr (by rw [ShrincsGolfCandidate.S2769.Machine.hlpDispA_length] <;> decide)))
    (.inl (by rw [loopCode_len] <;> decide)))
    (.inr (by rw [ShrincsGolfCandidate.S2769.Machine.hlpPackStub_length] <;> decide)))
    (.inl (by rw [loopCode_len] <;> decide))

theorem tab_at (len : im.code.length = 4447) : CodeAt (program im pre) 0x24e0 FoldGen.tabCode := by
  refine ⟨by decide,by decide,by rw [FoldGen.tabCode_length]; decide,?_⟩
  change FoldGen.tabCode <+: (entry :: put (put (put (put (put (put (put (put (put (put (put (im.code.drop 1) 995 loopCode) 1067 stubCode) 1335 FoldGen.tabCode) 1363 ShrincsGolfCandidate.S2769.Machine.hlpSeg6) 1272 seg5aH) 1397 ShrincsGolfCandidate.S2769.Machine.hlpSeg5b) 702 ShrincsGolfCandidate.S2769.Machine.hlpSeg45) 378 ShrincsGolfCandidate.S2769.Machine.hlpDispA) 1405 ShrincsGolfCandidate.S2769.Machine.hlpDispB) 630 ShrincsGolfCandidate.S2769.Machine.hlpPackStub) 1185 LzSg.genCode).drop (1335+1)
  rw [List.drop_succ_cons]
  exact put_prefix (put_prefix (put_prefix (put_prefix (put_prefix (put_prefix (put_prefix (put_prefix (put_at (by rw [len2 len]; decide))
    (.inl (by rw [FoldGen.tabCode_length] <;> decide))) (.inr (by rw [seg5aH_length] <;> decide)))
    (.inl (by rw [FoldGen.tabCode_length] <;> decide)))
    (.inr (by rw [ShrincsGolfCandidate.S2769.Machine.hlpSeg45_length] <;> decide)))
    (.inr (by rw [ShrincsGolfCandidate.S2769.Machine.hlpDispA_length] <;> decide)))
    (.inl (by rw [FoldGen.tabCode_length] <;> decide)))
    (.inr (by rw [ShrincsGolfCandidate.S2769.Machine.hlpPackStub_length] <;> decide)))
    (.inr (by rw [LzSg.genCode_length] <;> decide))

theorem stub_at (len : im.code.length = 4447) : CodeAt (program im pre) 0x20b0 stubCode := by
  refine ⟨by decide,by decide,by rw [stubCode_len]; decide,?_⟩
  change stubCode <+: (entry :: put (put (put (put (put (put (put (put (put (put (put (im.code.drop 1) 995 loopCode) 1067 stubCode) 1335 FoldGen.tabCode) 1363 ShrincsGolfCandidate.S2769.Machine.hlpSeg6) 1272 seg5aH) 1397 ShrincsGolfCandidate.S2769.Machine.hlpSeg5b) 702 ShrincsGolfCandidate.S2769.Machine.hlpSeg45) 378 ShrincsGolfCandidate.S2769.Machine.hlpDispA) 1405 ShrincsGolfCandidate.S2769.Machine.hlpDispB) 630 ShrincsGolfCandidate.S2769.Machine.hlpPackStub) 1185 LzSg.genCode).drop (1067+1)
  rw [List.drop_succ_cons]
  exact put_prefix (put_prefix (put_prefix (put_prefix (put_prefix (put_prefix (put_prefix (put_prefix (put_prefix (put_at (by rw [len1 len]; decide))
    (.inl (by rw [stubCode_len] <;> decide))) (.inl (by rw [stubCode_len] <;> decide)))
    (.inl (by rw [stubCode_len] <;> decide))) (.inl (by rw [stubCode_len] <;> decide)))
    (.inr (by rw [ShrincsGolfCandidate.S2769.Machine.hlpSeg45_length] <;> decide)))
    (.inr (by rw [ShrincsGolfCandidate.S2769.Machine.hlpDispA_length] <;> decide)))
    (.inl (by rw [stubCode_len] <;> decide)))
    (.inr (by rw [ShrincsGolfCandidate.S2769.Machine.hlpPackStub_length] <;> decide)))
    (.inl (by rw [stubCode_len] <;> decide))

/-- Yukon X4a: the packer's `seg6` at 0x2550 (packer-tail move: Sikloon-btc, submission f21e2a3d). -/
theorem prepH3_at (len : im.code.length = 4447) : CodeAt (program im pre) 0x20e4 stubPad := by
  have h := CodeAt.sub (stub_at (pre:=pre) len) 13 4 (by rw [stubCode_len])
  rwa [show (stubCode.drop 13).take 4 = stubPad by decide] at h

theorem seg6_at (len : im.code.length = 4447) :
    CodeAt (program im pre) 0x2550 ShrincsGolfCandidate.S2769.Machine.hlpSeg6 := by
  refine ⟨by decide,by decide,by rw [ShrincsGolfCandidate.S2769.Machine.hlpSeg6_length]; decide,?_⟩
  change ShrincsGolfCandidate.S2769.Machine.hlpSeg6 <+: (entry :: put (put (put (put (put (put (put (put (put (put (put (im.code.drop 1) 995 loopCode) 1067 stubCode) 1335 FoldGen.tabCode) 1363 ShrincsGolfCandidate.S2769.Machine.hlpSeg6) 1272 seg5aH) 1397 ShrincsGolfCandidate.S2769.Machine.hlpSeg5b) 702 ShrincsGolfCandidate.S2769.Machine.hlpSeg45) 378 ShrincsGolfCandidate.S2769.Machine.hlpDispA) 1405 ShrincsGolfCandidate.S2769.Machine.hlpDispB) 630 ShrincsGolfCandidate.S2769.Machine.hlpPackStub) 1185 LzSg.genCode).drop (1363+1)
  rw [List.drop_succ_cons]
  exact put_prefix (put_prefix (put_prefix (put_prefix (put_prefix (put_prefix (put_prefix (put_at (by rw [len3 len]; decide)) (.inr (by rw [seg5aH_length] <;> decide)))
    (.inl (by rw [ShrincsGolfCandidate.S2769.Machine.hlpSeg6_length] <;> decide)))
    (.inr (by rw [ShrincsGolfCandidate.S2769.Machine.hlpSeg45_length] <;> decide)))
    (.inr (by rw [ShrincsGolfCandidate.S2769.Machine.hlpDispA_length] <;> decide)))
    (.inl (by rw [ShrincsGolfCandidate.S2769.Machine.hlpSeg6_length] <;> decide)))
    (.inr (by rw [ShrincsGolfCandidate.S2769.Machine.hlpPackStub_length] <;> decide)))
    (.inr (by rw [LzSg.genCode_length] <;> decide))

/-- Yukon X4b: the first piece of the packer's last stage at 0x2414; Yukon RN: after `Lz.bH` at 0x23e4. -/
theorem seg5aH_at (len : im.code.length = 4447) : CodeAt (program im pre) 0x23e4 seg5aH := by
  refine ⟨by decide,by decide,by rw [seg5aH_length]; decide,?_⟩
  change seg5aH <+: (entry :: put (put (put (put (put (put (put (put (put (put (put (im.code.drop 1) 995 loopCode) 1067 stubCode) 1335 FoldGen.tabCode) 1363 ShrincsGolfCandidate.S2769.Machine.hlpSeg6) 1272 seg5aH) 1397 ShrincsGolfCandidate.S2769.Machine.hlpSeg5b) 702 ShrincsGolfCandidate.S2769.Machine.hlpSeg45) 378 ShrincsGolfCandidate.S2769.Machine.hlpDispA) 1405 ShrincsGolfCandidate.S2769.Machine.hlpDispB) 630 ShrincsGolfCandidate.S2769.Machine.hlpPackStub) 1185 LzSg.genCode).drop (1272+1)
  rw [List.drop_succ_cons]
  exact put_prefix (put_prefix (put_prefix (put_prefix (put_prefix (put_prefix (put_at (by rw [len4 len]; decide)) (.inl (by rw [seg5aH_length] <;> decide)))
    (.inr (by rw [ShrincsGolfCandidate.S2769.Machine.hlpSeg45_length] <;> decide)))
    (.inr (by rw [ShrincsGolfCandidate.S2769.Machine.hlpDispA_length] <;> decide)))
    (.inl (by rw [seg5aH_length] <;> decide)))
    (.inr (by rw [ShrincsGolfCandidate.S2769.Machine.hlpPackStub_length] <;> decide)))
    (.inr (by rw [LzSg.genCode_length] <;> decide))

theorem seg5a_at (len : im.code.length = 4447) : CodeAt (program im pre) 0x2414 ShrincsGolfCandidate.S2769.Machine.hlpSeg5a :=
  CodeAt.sub (seg5aH_at len) 12 18 (by decide)

/-- Yukon RN: the books generator's start and layer head (first part) at 0x23e4. -/
theorem bH_at (len : im.code.length = 4447) : CodeAt (program im pre) 0x23e4 Lz.bH :=
  CodeAt.sub (seg5aH_at len) 0 12 (by decide)

/-- Yukon X4b: the second piece at 0x25d8. -/
theorem seg5b_at (len : im.code.length = 4447) : CodeAt (program im pre) 0x25d8 ShrincsGolfCandidate.S2769.Machine.hlpSeg5b := by
  refine ⟨by decide,by decide,by rw [ShrincsGolfCandidate.S2769.Machine.hlpSeg5b_length]; decide,?_⟩
  change ShrincsGolfCandidate.S2769.Machine.hlpSeg5b <+: (entry :: put (put (put (put (put (put (put (put (put (put (put (im.code.drop 1) 995 loopCode) 1067 stubCode) 1335 FoldGen.tabCode) 1363 ShrincsGolfCandidate.S2769.Machine.hlpSeg6) 1272 seg5aH) 1397 ShrincsGolfCandidate.S2769.Machine.hlpSeg5b) 702 ShrincsGolfCandidate.S2769.Machine.hlpSeg45) 378 ShrincsGolfCandidate.S2769.Machine.hlpDispA) 1405 ShrincsGolfCandidate.S2769.Machine.hlpDispB) 630 ShrincsGolfCandidate.S2769.Machine.hlpPackStub) 1185 LzSg.genCode).drop (1397+1)
  rw [List.drop_succ_cons]
  exact put_prefix (put_prefix (put_prefix (put_prefix (put_prefix (put_at (by rw [len5 len]; decide))
    (.inr (by rw [ShrincsGolfCandidate.S2769.Machine.hlpSeg45_length] <;> decide)))
    (.inr (by rw [ShrincsGolfCandidate.S2769.Machine.hlpDispA_length] <;> decide)))
    (.inl (by rw [ShrincsGolfCandidate.S2769.Machine.hlpSeg5b_length] <;> decide)))
    (.inr (by rw [ShrincsGolfCandidate.S2769.Machine.hlpPackStub_length] <;> decide)))
    (.inr (by rw [LzSg.genCode_length] <;> decide))

/-- Yukon X7 + P6c: stage 3 setup/loop, stage 4, `quad61`, `bMLQuot` (0x1c04) and 1w NOP at 0x1afc (83w). -/
theorem seg45_at (len : im.code.length = 4447) : CodeAt (program im pre) 0x1afc ShrincsGolfCandidate.S2769.Machine.hlpSeg45 := by
  refine ⟨by decide,by decide,by rw [ShrincsGolfCandidate.S2769.Machine.hlpSeg45_length]; decide,?_⟩
  change ShrincsGolfCandidate.S2769.Machine.hlpSeg45 <+: (entry :: put (put (put (put (put (put (put (put (put (put (put (im.code.drop 1) 995 loopCode) 1067 stubCode) 1335 FoldGen.tabCode) 1363 ShrincsGolfCandidate.S2769.Machine.hlpSeg6) 1272 seg5aH) 1397 ShrincsGolfCandidate.S2769.Machine.hlpSeg5b) 702 ShrincsGolfCandidate.S2769.Machine.hlpSeg45) 378 ShrincsGolfCandidate.S2769.Machine.hlpDispA) 1405 ShrincsGolfCandidate.S2769.Machine.hlpDispB) 630 ShrincsGolfCandidate.S2769.Machine.hlpPackStub) 1185 LzSg.genCode).drop (702+1)
  rw [List.drop_succ_cons]
  exact put_prefix (put_prefix (put_prefix (put_prefix (put_at (by rw [len6 len]; decide))
    (.inr (by rw [ShrincsGolfCandidate.S2769.Machine.hlpDispA_length] <;> decide)))
    (.inl (by rw [ShrincsGolfCandidate.S2769.Machine.hlpSeg45_length] <;> decide)))
    (.inr (by rw [ShrincsGolfCandidate.S2769.Machine.hlpPackStub_length] <;> decide)))
    (.inl (by rw [ShrincsGolfCandidate.S2769.Machine.hlpSeg45_length] <;> decide))

theorem bMLQuot_at (len : im.code.length = 4447) :
    CodeAt (program im pre) 0x1c04 ShrincsGolfCandidate.S2769.Machine.hlpBMLQuot := by
  have r := CodeAt.sub (seg45_at (pre:=pre) len) 66 16 (by rw [ShrincsGolfCandidate.S2769.Machine.hlpSeg45_length]; decide)
  rw [show (ShrincsGolfCandidate.S2769.Machine.hlpSeg45.drop 66).take 16 = ShrincsGolfCandidate.S2769.Machine.hlpBMLQuot by decide] at r
  exact r

/-- Yukon X9: stage 3's dispatch pieces at 0x15ec and 0x25f8 (packer pieces: iwantaname21, submission 733dc9e1). -/
theorem dispA_at (len : im.code.length = 4447) : CodeAt (program im pre) 0x15ec ShrincsGolfCandidate.S2769.Machine.hlpDispA := by
  refine ⟨by decide,by decide,by rw [ShrincsGolfCandidate.S2769.Machine.hlpDispA_length]; decide,?_⟩
  change ShrincsGolfCandidate.S2769.Machine.hlpDispA <+: (entry :: put (put (put (put (put (put (put (put (put (put (put (im.code.drop 1) 995 loopCode) 1067 stubCode) 1335 FoldGen.tabCode) 1363 ShrincsGolfCandidate.S2769.Machine.hlpSeg6) 1272 seg5aH) 1397 ShrincsGolfCandidate.S2769.Machine.hlpSeg5b) 702 ShrincsGolfCandidate.S2769.Machine.hlpSeg45) 378 ShrincsGolfCandidate.S2769.Machine.hlpDispA) 1405 ShrincsGolfCandidate.S2769.Machine.hlpDispB) 630 ShrincsGolfCandidate.S2769.Machine.hlpPackStub) 1185 LzSg.genCode).drop (378+1)
  rw [List.drop_succ_cons]
  exact put_prefix (put_prefix (put_prefix (put_at (by rw [len7 len]; decide)) (.inl (by rw [ShrincsGolfCandidate.S2769.Machine.hlpDispA_length] <;> decide)))
    (.inl (by rw [ShrincsGolfCandidate.S2769.Machine.hlpDispA_length] <;> decide)))
    (.inl (by rw [ShrincsGolfCandidate.S2769.Machine.hlpDispA_length] <;> decide))

theorem dispB_at (len : im.code.length = 4447) : CodeAt (program im pre) 0x25f8 ShrincsGolfCandidate.S2769.Machine.hlpDispB := by
  refine ⟨by decide,by decide,by rw [ShrincsGolfCandidate.S2769.Machine.hlpDispB_length]; decide,?_⟩
  change ShrincsGolfCandidate.S2769.Machine.hlpDispB <+: (entry :: put (put (put (put (put (put (put (put (put (put (put (im.code.drop 1) 995 loopCode) 1067 stubCode) 1335 FoldGen.tabCode) 1363 ShrincsGolfCandidate.S2769.Machine.hlpSeg6) 1272 seg5aH) 1397 ShrincsGolfCandidate.S2769.Machine.hlpSeg5b) 702 ShrincsGolfCandidate.S2769.Machine.hlpSeg45) 378 ShrincsGolfCandidate.S2769.Machine.hlpDispA) 1405 ShrincsGolfCandidate.S2769.Machine.hlpDispB) 630 ShrincsGolfCandidate.S2769.Machine.hlpPackStub) 1185 LzSg.genCode).drop (1405+1)
  rw [List.drop_succ_cons]
  exact put_prefix (put_prefix (put_at (by rw [len8 len]; decide))
    (.inr (by rw [ShrincsGolfCandidate.S2769.Machine.hlpPackStub_length] <;> decide)))
    (.inr (by rw [LzSg.genCode_length] <;> decide))

/-- Yukon R-b (idea: iwantaname21, submission b2b61243): the header's tail stub and the packer at 0x19dc. -/
theorem packStub_at (len : im.code.length = 4447) : CodeAt (program im pre) 0x19dc ShrincsGolfCandidate.S2769.Machine.hlpPackStub := by
  refine ⟨by decide,by decide,by rw [ShrincsGolfCandidate.S2769.Machine.hlpPackStub_length]; decide,?_⟩
  change ShrincsGolfCandidate.S2769.Machine.hlpPackStub <+: (entry :: put (put (put (put (put (put (put (put (put (put (put (im.code.drop 1) 995 loopCode) 1067 stubCode) 1335 FoldGen.tabCode) 1363 ShrincsGolfCandidate.S2769.Machine.hlpSeg6) 1272 seg5aH) 1397 ShrincsGolfCandidate.S2769.Machine.hlpSeg5b) 702 ShrincsGolfCandidate.S2769.Machine.hlpSeg45) 378 ShrincsGolfCandidate.S2769.Machine.hlpDispA) 1405 ShrincsGolfCandidate.S2769.Machine.hlpDispB) 630 ShrincsGolfCandidate.S2769.Machine.hlpPackStub) 1185 LzSg.genCode).drop (630+1)
  rw [List.drop_succ_cons]
  exact put_prefix (put_at (by rw [len9 len]; decide))
    (.inl (by rw [ShrincsGolfCandidate.S2769.Machine.hlpPackStub_length] <;> decide))

/-- Yukon R-f (idea: RKursatV, submission 9f8877ef): the F-row generator at 0x2288. -/
theorem gen_at (len : im.code.length = 4447) : CodeAt (program im pre) 0x2288 LzSg.genCode := by
  refine ⟨by decide,by decide,by rw [LzSg.genCode_length]; decide,?_⟩
  change LzSg.genCode <+: (entry :: put (put (put (put (put (put (put (put (put (put (put (im.code.drop 1) 995 loopCode) 1067 stubCode) 1335 FoldGen.tabCode) 1363 ShrincsGolfCandidate.S2769.Machine.hlpSeg6) 1272 seg5aH) 1397 ShrincsGolfCandidate.S2769.Machine.hlpSeg5b) 702 ShrincsGolfCandidate.S2769.Machine.hlpSeg45) 378 ShrincsGolfCandidate.S2769.Machine.hlpDispA) 1405 ShrincsGolfCandidate.S2769.Machine.hlpDispB) 630 ShrincsGolfCandidate.S2769.Machine.hlpPackStub) 1185 LzSg.genCode).drop (1185+1)
  rw [List.drop_succ_cons]
  exact put_at (by rw [len10 len]; decide)

/-- Yukon R-f: the program's code, by definition. -/
theorem program_code : (program im pre).code = entry :: put (put (put (put (put (put (put (put (put (put (put (im.code.drop 1) 995 loopCode) 1067 stubCode) 1335 FoldGen.tabCode) 1363 ShrincsGolfCandidate.S2769.Machine.hlpSeg6) 1272 seg5aH) 1397 ShrincsGolfCandidate.S2769.Machine.hlpSeg5b) 702 ShrincsGolfCandidate.S2769.Machine.hlpSeg45) 378 ShrincsGolfCandidate.S2769.Machine.hlpDispA) 1405 ShrincsGolfCandidate.S2769.Machine.hlpDispB) 630 ShrincsGolfCandidate.S2769.Machine.hlpPackStub) 1185 LzSg.genCode := rfl

theorem entry_at : CodeAt (program im pre) 0x1000 [entry] := by
  refine ⟨by decide,by decide,by decide,?_⟩
  show [entry] <+: List.drop 0 (program im pre).code
  rw [List.drop_zero, program_code]
  exact List.cons_prefix_cons.mpr ⟨rfl, List.nil_prefix⟩

theorem program_at (len : im.code.length = 4447)
    (boot : CodeAt (program im pre) 0x4e68 embedded) :
    CodeAt (program im pre) 0x1000 [entry] ∧
    Schedule (program im pre) ∧
    CodeAt (program im pre) 0x5080 LzSg.stage := by
  obtain ⟨synth,stage⟩ := Fold91.split_code (a:=synthCode) (b:=LzSg.stage) boot
  rw [Fold91.next,synth_length] at stage
  exact ⟨entry_at,schedule synth,stage⟩

private theorem jump {s : MachineState} {p : Word} {d : BitVec 21}
    (hf : fetch im s = some (.base (.JAL .x0 d)))
    (hp : s.pc + signExtend21 d = p) :
    Steps im s 1 1 (s.setPC p) := by
  have hs : ordinaryStep s (.base (.JAL .x0 d)) = some (s.setPC p) := by
    simp [ordinaryStep,memoryArgumentsValid,memAccess,execInstrBr,MachineState.setReg,hp]
  exact Steps.step hf hs (Steps.refl _)

shrincs_block stub0Block := symRun {} stub0Code 0x20b0#64 2
shrincs_block copyHeadBlock := symRun {} copyHead 0x20d0#64 3

/-- The route table written by the third pass is `routeTab` (Yukon R1). -/
theorem tab_words : Lz.natBytes 1184 Lz.sgTabNat = Survive.wordsLE routeTab := by decide +kernel

/-- Start-up steps beyond the three passes and the fold tables: the entry jump, `stub0Code`,
`copyHead`, the `jal`/`ret` call to `memcpySub` at `0x1410` (148 words) and `backCode` (Yukon R1 + P6c). -/
abbrev copySteps : Nat := 1 + 2 + 3 + 1 + 5 * 148 + 1 + 1

abbrev setupSteps := NttBoot.bootSteps + synthSteps + LzSg.stageSteps + 12169 + copySteps
abbrev setupCycles := NttBoot.bootCycles + synthSteps + LzSg.stageSteps + 17299 + copySteps

theorem startup {s : MachineState} (len : im.code.length = 4447)
    (boot : CodeAt (program im pre) 0x4e68 embedded)
    (hcpy : CodeAt (program im pre) 0x1410 (routeCopyCode ++ [0x00008067#32]))
    (bR1 : CodeAt (program im pre) 0x42bc Lz.bR1) (bP : CodeAt (program im pre) 0x40ec Lz.bP)
    (bR2 : CodeAt (program im pre) 0x4b78 Lz.bR2) (bgen : CodeAt (program im pre) 0x266c Lz.bEnd)
    (bT : CodeAt (program im pre) 0x28b0 Lz.bT) (rt : CodeAt (program im pre) 0x28c4 Lz.rtCode)
    (driverAt : CodeAt (program im pre) 0x1604 (NttBoot.driver rear))
    (np : pre.length = 4896) (full : pre ++ FoldStream.dst = SigWindow.dst)
    (hp : s.pc = 0x1000) (hr0 : s.getReg .x2 = W 0xfff9f0)
    (empty0 : Blank s) (ld0 : DataAt (LzSg.dataC ++ LzSg.data) 0xfff9f0 s)
    (hz : ∀ a : Word, 0xff2970 ≤ a.toNat → (a.toNat < 0xfff9f0 ∨ 0x1000000 ≤ a.toNat) →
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
  have hs0 : CodeAt (program im pre) 0x20b0#64 stub0Code := CodeAt.sub hst 0 2 (by decide)
  have hpB : CodeAt (program im pre) 0x20b8#64 LzSg.passBCode := CodeAt.sub hst 2 1 (by decide)
  have hpC : CodeAt (program im pre) 0x20bc#64 LzSg.passCCode := CodeAt.sub hst 3 5 (by decide)
  have hcH : CodeAt (program im pre) 0x20d0#64 copyHead := CodeAt.sub hst 8 3 (by decide)
  have hcC : CodeAt (program im pre) 0x20dc#64 copyCallCode := CodeAt.sub hst 11 1 (by decide)
  have hcB : CodeAt (program im pre) 0x20e0#64 backCode := CodeAt.sub hst 12 1 (by decide)
  have hcM : CodeAt (program im pre) 0x1410#64 routeCopyCode := CodeAt.sub hcpy 0 5 (by decide)
  have hcR : CodeAt (program im pre) 0x1424#64 [0x00008067#32] := CodeAt.sub hcpy 5 1 (by decide)
  obtain ⟨dC, dD⟩ := split_data (b := 0xfffaa0) ld0 (by rw [LzSg.dataC_length]) (by rw [LzSg.dataC_length])
  let u00 := s.setPC 0x20b0
  have dec : decodeInstruction entry = some (.base (.JAL .x0 4272#21)) := rfl
  have su00 : Steps (program im pre) s 1 1 u00 :=
    jump ((CodeAt.fetch_at hf 0 entry rfl s hp).trans dec) (by rw [hp];rfl)
  have st0 := symRun_sound stub0Block hs0 u00 rfl (by simp only [stub0Block.res, Result.obligs, Oblig.all])
  let u0 := stub0Block.res.toState u00
  have u0pc : u0.pc = 0x4fc4#64 := rfl
  have u0_2 : u0.getReg .x2 = W 0xfffaa0 := by
    rw [show u0.getReg .x2 = s.getReg .x2 + BitVec.ofNat 64 176 from rfl, hr0]; rfl
  have u0mem : ∀ q, u0.getMem q = s.getMem q := fun q =>
    (SymState.memEq_of_nil (st := stub0Block.res.st) rfl u00 _ q).trans MachineState.getMem_setPC
  have tabAt : CodeAt (program im pre) 0x24e0 FoldGen.tabCode := tab_at len
  obtain ⟨f,sf,fp,f2,fd,fm⟩ := FoldGen.sg_fold_run h.foldGlue tabAt u0 u0pc u0_2
    (fun i hi => (u0mem _).trans (dD i hi))
    (fun a lo hi => (u0mem _).trans (hz a (by omega) (.inl (by omega))))
  rw [← FoldGen.sg_fold_bytes] at fd
  have fm' (q : Word) (hq : q.toNat < 0xff3c90 ∨ 0xff4a40 ≤ q.toNat) : f.getMem q = s.getMem q :=
    (fm q hq).trans (u0mem q)
  have hall : DataAt (Lz.natBytes (176 + 1376) Lz.sgNatAll) 0xfff9f0 f := by
    rw [LzSg.dataAll_eq]
    intro i hi
    rw [List.length_append, LzSg.dataC_length, LzSg.data_length] at hi
    exact (fm' _ (.inr (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega))).trans (ld0 i (by
      rw [List.length_append, LzSg.dataC_length, LzSg.data_length]; exact hi))
  obtain ⟨u,k,cg,hk,hkc,uk,up,ld,lc,lt,um⟩ :=
    LzSg.run hs (CodeAt.sub h.prepare 0 3 (by decide)) hpB hpC (gen_at len) rt bR1 bP bR2 bgen (bH_at len) bT
      SigWindow.dst_len dst_match RankBoot.sgCompact_len comp_match f fp f2 hall fd
      (fun a lo hor => (fm' a (by omega)).trans (hz a lo (by omega)))
  have hk' : k ≤ 100081 := hk
  have hkc' : cg ≤ 100081 := hkc
  rw [tab_words] at lt
  have st1 := symRun_sound copyHeadBlock hcH u up (by simp only [copyHeadBlock.res, Result.obligs, Oblig.all])
  let u1 := copyHeadBlock.res.toState u
  have u1pc : u1.pc = 0x20dc#64 := rfl
  have u1_10 : u1.getReg .x10 = cw 0xff5000 := rfl
  have u1_11 : u1.getReg .x11 = cw 0xfdf000 := rfl
  have u1_12 : u1.getReg .x12 = cw (0xff5000 + 8 * 148) := rfl
  have u1mem : ∀ q, u1.getMem q = u.getMem q := SymState.memEq_of_nil (st := copyHeadBlock.res.st) rfl u _
  have hfC : fetch (program im pre) u1 = some (.base (.JAL .x1 2093876#21)) := by
    rw [CodeAt.fetch_at hcC 0 0xb34ff0ef#32 rfl u1 (by rw [u1pc]; rfl)]; rfl
  have su1c := Steps.of_jal_ra hfC
  let u1' := (u1.setReg .x1 (u1.pc + 4#64)).setPC (u1.pc + signExtend21 2093876#21)
  have u1'pc : u1'.pc = 0x1410#64 := by show u1.pc + signExtend21 2093876#21 = _; rw [u1pc]; rfl
  have u1'ra : u1'.getReg .x1 = 0x20e0#64 := by
    simp only [u1', MachineState.getReg_setPC]; rw [MachineState.getReg_setReg_eq (by decide), u1pc]; rfl
  have u1'mem : ∀ q, u1'.getMem q = u.getMem q := fun q => u1mem q
  obtain ⟨u2,su2,u2pc,u2r,u2m,u2c⟩ := routeCopy_run (n := 148) hcM u1'pc (by decide)
    (by simp only [u1', MachineState.getReg_setPC]; rw [MachineState.getReg_setReg_ne _ _ _ _ (by decide)]; exact u1_10)
    (by simp only [u1', MachineState.getReg_setPC]; rw [MachineState.getReg_setReg_ne _ _ _ _ (by decide)]; exact u1_11)
    (by simp only [u1', MachineState.getReg_setPC]; rw [MachineState.getReg_setReg_ne _ _ _ _ (by decide)]; exact u1_12)
    (by decide) (by decide) (by decide) (by decide) (by decide)
  have su2r := Steps.of_ret hcR 0 rfl u2 (u2pc.trans (by decide))
  rw [u2r .x1 (by decide), u1'ra, show (0x20e0#64 : Word) &&& ~~~1#64 = 0x20e0#64 by decide] at su2r
  let u2' := u2.setPC 0x20e0
  have decB : decodeInstruction 0x5fd0206f#32 = some (.base (.JAL .x0 11772#21)) := rfl
  have hfB : fetch (program im pre) u2' = some (.base (.JAL .x0 11772#21)) :=
    (CodeAt.fetch_at hcB 0 0x5fd0206f#32 rfl u2' rfl).trans decB
  have su3 : Steps (program im pre) u2' 1 1 (u2'.setPC 0x4edc) := jump hfB rfl
  let u3 := u2'.setPC 0x4edc
  have u3m : ∀ q : Word, (q.toNat < 0xfdf000 ∨ 0xfdf4a0 ≤ q.toNat) → u3.getMem q = u.getMem q := by
    intro q hq
    simp only [u3, u2', MachineState.getMem_setPC]
    rw [u2m q (by
      intro r hr; rw [List.mem_singleton] at hr; subst hr; simp only; omega), u1'mem]
  have route3 : RouteTabAt u3 := by
    intro i hi
    have hc := u2c i hi
    unfold ccell at hc
    simp only [u3, u2', MachineState.getMem_setPC]
    rw [hc, u1'mem]
    exact RankBoot.CwGen.dataAt_word lt (by rw [routeTab_length]; exact hi)
  have su : Steps (program im pre) s (1+2+12169+k+3+1+5*148+1+1) (1+2+17299+cg+3+1+5*148+1+1) u3 :=
    (((((((su00.trans st0).trans sf).trans uk).trans st1).trans su1c).trans su2).trans su2r).trans su3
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
  have hg := loop_at (pre:=pre) len
  have hloop : CodeAt (program im pre) 0x1f90 (RankBoot.CwGen.sl 13 71) := CodeAt.sub hg 0 71 (by decide)
  have hback : CodeAt (program im pre) 0x20ac [backJump] := CodeAt.sub hg 71 1 (by decide)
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
