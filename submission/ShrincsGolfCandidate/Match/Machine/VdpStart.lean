-- Modified 2026-12-22 (Yukon, HTV relink; ours)
-- Modified 2026-12-22 (Yukon, B44: relinked; ours)
-- Modified 2026-12-21 (v234, row2: fuse paired rows with packed stores, encode the schedule, reuse rank cursors and delay the mask, following #7b (idea: RKursatV, submission 0ba8e4cd) and EV (idea: ty-perbole, submission e4c66d28)): verify 8,941 -> 8,841 B, VF_OWN 256,911 -> 249,373, total 33,505.
-- Modified 2026-12-21 (Yukon, Rodec: move disk and descriptors, link installer, +275 steps and cycles; idea: yukonautominer, submission ec8429a8)
-- Modified 2026-12-21 (Yukon, P3v: verifier peepholes, SmMerge sharing, and modular residue/carry-add helper sharing; ours)
-- Modified 2026-12-20 (Yukon, EV: the verifier's fold-table generator drops its final zero store and pointer step, the pointer step moving into the packed-key routine's spare word before the second call; idea: ty-perbole, submission e4c66d28): verify 9,032 -> 9,024 B, VF_OWN -3
-- Modified 2026-12-20 (Yukon, M3: heavy kernel checks split into ranges; proof-only; ours)
-- Modified 2026-12-19 (Yukon, C16: the suffix decoder's unrolled digit scripts become a 64-byte op table read by a 17-word interpreter, with an 8-word entry stub copying the table to 0xfc0; idea: RKursatV, submission 979dcf0d (change 16)): verify 9,312 -> 9,032 B, VF_OWN +355
-- Modified 2026-12-19 (Yukon, C15: one field loop serves the unpacker's 133 chain fields, top quotient and four carried quotients, and the code behind it moves down 61 words; idea: RKursatV, submission 979dcf0d (change 15)): verify 9,556 -> 9,312 B, VF_OWN +78
-- Modified 2026-12-19 (Yukon, TL: the verifier fold's ten unrolled tree-word stores become a 3-word loop and the fold tail and boot code shift up 7 words; idea: RKursatV, submission 0ba8e4cd): verify 9,584 -> 9,556 B, VF_OWN +80
-- Modified 2026-12-19 (Yukon, RL: verifier relink, 14 nop words dropped and every jump across them re-encoded; ours): verify 9,640 -> 9,584 B, VF_OWN -18
-- Modified 2026-12-19 (Yukon, CL-b: the fold's 26 freed words are cashed, the code behind them moves up 0x68 bytes; idea: RKursatV, submission 0ba8e4cd): the late block at fold 174; addresses -0x68
-- Modified 2026-12-19 (Yukon, #7b: the row routine falls into the quad loop and the plain copy loop; the bulk copy and the `jal x3`/`jalr x3` pair go; idea: RKursatV, submission 0ba8e4cd): the start-up takes 12436 more steps
-- Modified 2026-12-19 (Yukon, F10h: the tail unpacker's last 17 words fill the verifier fold's two dead holes; idea: RKursatV, submission 0ba8e4cd): `early_at`, `late_at`; the start-up takes 2 more steps
-- Modified 2026-12-19 (Yukon, F10 cash: the fold-table generator moves into the fold's free words at 0x2cf0; idea: RKursatV, submission 0ba8e4cd)
-- Modified 2026-12-19 (Yukon, #8 cash 2: the tail unpacker's last block and the handoff jump move into the packed root's free words at 0x21e0 behind `j 0x21e0`; idea: RKursatV, submission 0ba8e4cd): the table generator is at 0x33bc; `fin_at`, `hj_at`
-- Modified 2026-12-19 (Yukon, #8 cash: the tail unpacker's 12-word spread/fill block moves into the merge routine's free words at 0x1fc4 and the boot block behind it moves up 12 words; idea: RKursatV, submission 0ba8e4cd): the table generator is at 0x33bc; `mid_at`
-- Modified 2026-12-18 (Yukon, V-t: the verifier's fold tables from 36 descriptor bytes (idea: kasimir47, submission 6439128f; RKursatV's table generator, PR 998, submission 61aa268a)): the start-up runs the generator glue at 0x1960/0x20d4 and two runs of `FoldGen.tabCode` at 0x33bc from the 36 descriptor bytes at 0xfffd20 (`vf_fold_run`, new) instead of the tape passes; it takes 94,710 steps and 99,840 cycles.
-- Modified 2026-12-18 (Yukon, V-r: the quad loop stops at the first zero fourth sum; idea: sharpbound, PR 1010, submission aae8d763-6749-40e8-bedc-5e2662638915, implemented from its note only): the start-up takes 93,344 steps (was 114,130).
-- Modified 2026-12-18 (Yukon, VC2: unpacker head in the entry block's skipped moves; the patched-constant approach follows RKursatV, submission b9562a43): the unpacker's head comes from the entry block's skipped moves; the start-up takes 114,130 steps.
-- Modified 2026-12-18 (Yukon, VC: tail-unpacker words in never-executed routine words; the patched-constant approach follows RKursatV, submission b9562a43): the unpacker's patch block comes from never-executed routine words; the start-up takes 114,128 steps.
-- Modified 2026-12-18 (Yukon, V14: start-up prepare words in ht_verify's dead words; RKursatV, submission b9562a43): the decoder exits to 0x1c70; the prepare words come from ht_verify's dead words; the start-up takes 114,125 steps.
-- Modified 2026-12-18 (Yukon, V13: boot handoff and tape set-up in bgs_verify's dead words; RKursatV, submission b9562a43): the entry reaches the tape set-up at 0x1960; the handoff and set-up come from bgs_verify's dead words; the start-up takes 114,123 steps.
-- Modified 2026-12-18 (Yukon, V12: start-up fold body in the packed-key routine's dead words; RKursatV, submission b9562a43): the index pass is at 0x3454; the fold body and exit come from the packed-key routine's dead words.
-- Modified 2026-12-18 (Yukon, X6: fold dictionary stops at key 204): the payload is read at 0xfffc70; the dictionary pass gets the zero dword at 0xfffb18 from the initial memory; the start-up is 32 steps shorter (7,298 / 114,121).
-- Modified 2026-12-18 (Yukon, E1: fold dictionary escapes): the payload is read at 0xfffc60.
-- Modified 2026-12-18 (Yukon, Q7: bruce-104's dictionary base fold on the C1 decoder): the start-up is 2 steps shorter (7,330 / 114,153); the fold is bruce-104's, PR 1014 (ee0d7198), ported from PiHiker's dictionary pass to the Yukon C1 nibble decoder.
-- Modified 2026-12-18 (Yukon, Q6 = P6 = Y6 on PR 1018: verifier info rows as a byte stream): verifier pcs behind the tail unpacker moved up 8 bytes; the disk is at 0xfffc40 (rank part at 0xfffd48), the decoder at 0x3478; the start-up takes 114,155 steps; the verifier stores the 72 info rows as header nibbles and big-endian bytes (cut C5): disk 960 bytes at 0xfffc40, verifier 10,528 bytes.
-- Modified 2026-12-18 (Yukon, Q5 = P5 = Y5 on PR 1018: verifier fold dictionary nibble code): the disk (264-byte fold payload, rank part at 0xfffc78) is at 0xfffb70; the tape passes take 7,332 steps (dictionary 4,613); the start-up takes 112,567 steps; the payload is at 0xfffb70; the fold dictionary is stored as 103 nibble bytes and 19 escapes (cut C1): disk 1,168 bytes at 0xfffb70, verifier 10,728 bytes.
-- Modified 2026-12-18 (Yukon, Q3 = P3 = Y3 on PR 1018: verifier rounds generator): verifier pcs behind the tail unpacker moved up 40 bytes; the disk is at 0xfffa60 (fold payload, eight zero bytes, rank part at 0xfffc78), the decoder at 0x3470; the start-up takes 110,714 steps; the verifier stores round rows 0, 1, 2 and 14 and generates rows 3..13 at start-up (cut C3): disk 1,440 bytes at 0xfffa60, verifier 10,912 bytes.
-- Modified 2026-12-18 (Yukon, Q2 = P2 = Y2 on PR 1018: verifier info rows copy): verifier pcs behind the tail unpacker moved up 64 bytes; the disk is at 0xfffa10, the decoder at 0x3448, the rank part at 0xfffc20 after the tape passes; the start-up takes 110,720 steps; the verifier stores info rows 0..31 and 48..71 and copies rows 32..47 from rows 0..15 at start-up (cut C4): disk 1,520 bytes at 0xfffa10, verifier 10,952 bytes.
-- Modified 2026-12-18 (Yukon, Q1 = P1 = Y1 on PR 1018: verifier divisor fill): verifier pcs behind the tail unpacker moved up 36 bytes (dictionary loop 40); the disk (fold payload and `RankBoot.vsgCompact`) is at 0xfff990, the decoder at 0x33bc; after the tape passes (5,479 steps) the rank part is at 0xfffba0; the start-up takes 110,729 steps; the verifier stores divisors 0..9, 41, 42 and fills the 32 equal cells 9..40 at start-up (cut C2): disk 1,648 bytes at 0xfff990, verifier 11,016 bytes.
-- Modified 2026-12-18 (Yukon, Q1: bruce-104's fold set aside): this file is PR 1016's text again; bruce-104's dictionary base fold (PR 1014, submission ee0d7198) is set aside because the Yukon C1 link (Q5) replaces that dictionary pass; Q7 re-applies the fold to C1's decoder.
-- Modified 2026-12-18 (Yukon, merge M: bruce-104's dictionary base fold from PR 1014 (submission ee0d7198) on ty-perbole's PR 1016 (1faf5c68)): this file is the PR 1014 version, unchanged.
-- Modified 2026-12-17 by bruce-104. Fold the verifier dictionary base into an eight-byte unit offset.
-- Modified 2026-12-17 (Yukon, PR 996 rank generator in the PR 1006 verifier): the disk is the fold payload and the 1,248-byte rank part (`RankBoot.sgCompact`) at 0xfff910; the decoder starts at 0x33e4; the start-up takes 110,789 steps (was 111,761).
-- Modified 2026-12-17 by ty-perbole. Relink verifier helpers, fold and startup after sharing path routes.
-- Modified 2026-12-16 by ty-perbole. Count plain and table pairs, join parity paths.
-- Modified 2026-12-16 by ty-perbole. Adapt Sikloon-btc PR 994 (9a7f6b94) path schedules to a shorter fold and packed startup.
-- Modified 2026-12-16. Count the mask loop and share the pair-output routines.
-- Modified 2026-12-16. Share the indexed verifier-chain loads and setup, then relocate startup.
-- Modified 2026-12-16. Restore the verifier fold tape from a 528-byte payload before table synthesis, charging 5,478 steps and cycles.
-- Modified 2026-12-16. Rebase prasincs PR 992 boot loops on PiHiker PR 993 key generation and short verifier.
-- Modified 2026-12-16. Rebase prasincs PR 992 P3/P4 verifier loops onto Sikloon-btc PR 991 and adjust handoff, cycle counts and size.
-- Modified 2026-12-16 (Yukon, link P4): constant-step loop for the width-43 row table; base Yukon link P3 on PiHiker PR 984 (3a035605), itself from matejbester PR 974.
-- Modified 2026-12-16 (Yukon, link P3): verifier row-call block as counted loops; base Yukon link P2 on PiHiker PR 984 (3a035605), itself from matejbester PR 974.
-- Modified 2026-12-16 by PiHiker. Store the rank runs as keys to a two-byte dictionary.
-- Modified 2026-12-16 by PiHiker. Batch row copies in groups of four.
-- Modified 2026-12-16 by PiHiker. Decode the shared fold dictionary in memory.
-- Modified 2026-12-16 by PiHiker. Decode the shared fold dictionary in memory.
-- Modified 2026-12-16 by PiHiker. Install a verifier-only generated table prefix.
import ShrincsGolfCandidate.Match.Machine.VdpInstall
import ShrincsGolfCandidate.Match.Machine.VTapeIndex
import ShrincsGolfCandidate.Match.Machine.VTapeDict

namespace ShrincsGolfCandidate.S2769.Machine

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM order ftsEdgeOff)
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.Specs

set_option maxRecDepth 8000

namespace Survive

open NttBoot

set_option maxHeartbeats 2500000

private theorem m3_drop_step {α : Type} {a b : List α} (n w : Nat)
    (h1 : (a.drop n).take w = (b.drop n).take w) (h2 : a.drop (n + w) = b.drop (n + w)) :
    a.drop n = b.drop n := by
  rw [← List.take_append_drop w (a.drop n), ← List.take_append_drop w (b.drop n), h1, List.drop_drop,
    List.drop_drop, h2]
private theorem vdp_at : CodeAt verifyImage VF_PC_boot Vdp.synthCode := by
  have code : bootWords.take 122 = Vdp.synthCode :=
    m3_drop_step (a := bootWords.take 122) (b := Vdp.synthCode) 0 34 (by decide +kernel)
      (m3_drop_step (a := bootWords.take 122) (b := Vdp.synthCode) 34 34 (by decide +kernel)
      (m3_drop_step (a := bootWords.take 122) (b := Vdp.synthCode) 68 34 (by decide +kernel) (by decide +kernel)))
  rw [← code]
  exact CodeAt.sub codeAt_boot 0 122 (by decide +kernel)

/-- Yukon V-t: the generator glue sits in the packed-key routine's dead words 8..16 (0x1fd0) and in
`bgs_verify`'s dead words 218..221 (0x18e0); the generator itself is at 0x2a7c. -/
private theorem glueB_at : CodeAt verifyImage 0x1fa0 Vdp.glueBCode := by
  have link := CodeAt.sub codeAt_routines 951 9 (by rw [routineWords_length]; decide)
  rw [show (routineWords.drop 951).take 9 = Vdp.glueBCode by decide +kernel] at link
  exact link

private theorem glueA_at : CodeAt verifyImage 0x18c0 Vdp.glueACode := by
  have link := CodeAt.sub codeAt_routines 511 4 (by rw [routineWords_length]; decide)
  rw [show (routineWords.drop 511).take 4 = Vdp.glueACode by decide +kernel] at link
  exact link

private theorem tab_at : CodeAt verifyImage 0x2a44 FoldGen.tabCodeV := by
  have h := codeAt_tab
  rw [show VTape.tabWords = FoldGen.tabCodeV by decide] at h
  exact h

/-- Yukon F10h (idea: RKursatV, submission 0ba8e4cd): the unpacker's last blocks in the fold's dead words. -/
private theorem early_at : CodeAt verifyImage 0x2838 RankBoot.Tail.vearlyCode := by
  have g := CodeAt.sub codeAt_fold 0 5 (by rw [foldWords_length] <;> decide)
  rwa [show (foldWords.drop 0).take 5 = RankBoot.Tail.vearlyCode by decide +kernel,
    show VF_PC_fold + BitVec.ofNat 64 (4 * 0) = 0x2838 from rfl] at g

private theorem late_at : CodeAt verifyImage 0x2aa8 RankBoot.Tail.vlateCode := by
  have g := CodeAt.sub codeAt_fold 156 14 (by rw [foldWords_length] <;> decide)
  rwa [show (foldWords.drop 156).take 14 = RankBoot.Tail.vlateCode by decide +kernel,
    show VF_PC_fold + BitVec.ofNat 64 (4 * 156) = 0x2aa8 from rfl] at g

/-- Yukon #8 cash 2 (idea: RKursatV, submission 0ba8e4cd): the last block and the handoff jump sit in the
packed routine at 0x20d8..0x20f4. -/
private theorem fin_at : CodeAt verifyImage 0x20a8 RankBoot.Tail.vendCode := by
  have link := CodeAt.sub codeAt_routines 1017 7 (by rw [routineWords_length] <;> decide)
  rw [show (routineWords.drop 1017).take 7 = RankBoot.Tail.vendCode by decide +kernel] at link
  exact link

private theorem hj_at : CodeAt verifyImage 0x20c4 Vdp.handoffJCode := by
  have link := CodeAt.sub codeAt_routines 1024 1 (by rw [routineWords_length] <;> decide)
  rw [show (routineWords.drop 1024).take 1 = Vdp.handoffJCode by decide +kernel] at link
  exact link

/-- Yukon #8 cash (idea: RKursatV, submission 0ba8e4cd): the divisor loop and decoder setup occupy the 12 words
at 0x1ec4 in the merge routine. -/
private theorem mid_at : CodeAt verifyImage 0x1e94 RankBoot.Tail.vmidCode := by
  have link := CodeAt.sub codeAt_routines 884 12 (by rw [routineWords_length]; decide)
  rw [show (routineWords.drop 884).take 12 = RankBoot.Tail.vmidCode by decide +kernel] at link
  exact link

/-- Yukon V13 (RKursatV, submission b9562a43): the boot handoff and the tape set-up words sit in
`bgs_verify`'s dead words 182..185 and 218..221. -/
private theorem handoff_at : CodeAt verifyImage 0x183c Vdp.handoffCode := by
  have link := CodeAt.sub codeAt_routines 478 4 (by rw [routineWords_length]; decide)
  rw [show (routineWords.drop 478).take 4 = Vdp.handoffCode by decide +kernel] at link
  exact link

/-- Yukon V14 (RKursatV, submission b9562a43): six prepare words sit in `ht_verify`'s slots at 0x1bb8
and 0x1c4c, chained by jumps. -/
private theorem prepA_at : CodeAt verifyImage 0x1b98 Vdp.prepACode := by
  have link := CodeAt.sub codeAt_routines 693 4 (by rw [routineWords_length]; decide)
  rw [show (routineWords.drop 693).take 4 = Vdp.prepACode by decide +kernel] at link
  exact link

private theorem prepB_at : CodeAt verifyImage 0x1c2c Vdp.prepBCode := by
  have link := CodeAt.sub codeAt_routines 730 4 (by rw [routineWords_length]; decide)
  rw [show (routineWords.drop 730).take 4 = Vdp.prepBCode by decide +kernel] at link
  exact link

/-- Yukon VC (ours; the patched-constant approach follows RKursatV, submission b9562a43): Rodec uses words 51..54
of `CODE_decode_hmsg_fields` (routine words 191..194) for the divisor setup. The decoder adds the increment
and jumps to the store at 0x20d8 from routine words 222..223. -/
private theorem patchA_at : CodeAt verifyImage 0x13a0 RankBoot.Tail.patchA := by
  have link := CodeAt.sub codeAt_routines 183 4 (by rw [routineWords_length]; decide)
  rw [show (routineWords.drop 183).take 4 = RankBoot.Tail.patchA by decide +kernel] at link
  exact link

private theorem patchB_at : CodeAt verifyImage 0x1410 RankBoot.Tail.patchB := by
  have link := CodeAt.sub codeAt_routines 211 2 (by rw [routineWords_length]; decide)
  rw [show (routineWords.drop 211).take 2 = RankBoot.Tail.patchB by decide +kernel] at link
  exact link

/-- Yukon VC2 (ours; the patched-constant approach follows RKursatV, submission b9562a43): the unpacker's head sits in the entry block's skipped register
moves (entry words 40..45). -/
private theorem headH_at : CodeAt verifyImage 0x1078 RankBoot.Tail.headH := by
  have link := CodeAt.sub codeAt_entryWords 30 6 (by decide)
  rw [show (entryWords.drop 30).take 6 = RankBoot.Tail.headH by decide +kernel] at link
  exact link

private theorem vdp_keep_sig {s t : MachineState} {ranges : List (Nat × Nat)}
    (hm : MemEqOutside ranges s t) (hal : ∀ r ∈ ranges, r.1 % 8 = 0 ∧ r.2 % 8 = 0)
    (hlo : ∀ r ∈ ranges, 2834 ≤ r.1) :
    readBuffer t 80 2754 = readBuffer s 80 2754 := by
  unfold readBuffer
  apply congrArg (BitVec.ofNat (8 * 2754))
  apply Finset.sum_congr rfl
  intro j hj
  rw [hm.getByte hal]
  intro rng hrng
  have hj' := Finset.mem_range.mp hj
  rw [bv_ofNat_toNat_of_lt (by omega)]
  exact .inl (by have := hlo rng hrng; omega)

/-! ### Yukon V-t: the fold tables from 36 descriptor bytes

Idea: kasimir47, submission 6439128f; the generator is RKursatV's (`FoldGen.tabCode`, public PR 998, submission
61aa268a), proved in `FoldGen`.  The glue at 0x18e0 and 0x1fd0 sets the generator's constants and calls it twice: the
odd table (43 cells a row, modulus 7) at 0xff3c90 and the even table (54 cells, modulus 6) right after it, from the
18 descriptor halfwords (0xfffd00, read at `sp+48`). -/

shrincs_block vgABlock := symRun {} Vdp.glueACode 0x18c0#64 4
shrincs_block vgB1Block := symRun {} (Vdp.glueBCode.take 3) 0x1fa0#64 3
shrincs_block vgB2Block := symRun {} ((Vdp.glueBCode.drop 4).take 3) 0x1fb0#64 3

theorem vf_desc_odd : ∀ i < 9,
    (extractHalfword (bytesToWordLE ((VTape.descDisk.drop (8 * (i / 4))).take 8)) (i % 4)).toNat =
      FoldGen.descOdd.getD i 0 := by
  decide +kernel

theorem vf_desc_even : ∀ i < 9,
    (extractHalfword (bytesToWordLE ((VTape.descDisk.drop (8 * ((9 + i) / 4))).take 8)) ((9 + i) % 4)).toNat =
      FoldGen.descEven.getD i 0 := by
  decide +kernel

private theorem vfFoldT0 : (FoldStream.dst.drop 0).take 219 =
    ((paddedFoldTable (Fold91.row91 1) ++ paddedFoldTable (Fold91.row91 0)).drop 0).take 219 := by decide +kernel
private theorem vfFoldT1 : (FoldStream.dst.drop 219).take 219 =
    ((paddedFoldTable (Fold91.row91 1) ++ paddedFoldTable (Fold91.row91 0)).drop 219).take 219 := by decide +kernel
private theorem vfFoldT2 : (FoldStream.dst.drop 438).take 219 =
    ((paddedFoldTable (Fold91.row91 1) ++ paddedFoldTable (Fold91.row91 0)).drop 438).take 219 := by decide +kernel
private theorem vfFoldT3 : (FoldStream.dst.drop 657).take 219 =
    ((paddedFoldTable (Fold91.row91 1) ++ paddedFoldTable (Fold91.row91 0)).drop 657).take 219 := by decide +kernel
private theorem vfFoldT4 : (FoldStream.dst.drop 876).take 219 =
    ((paddedFoldTable (Fold91.row91 1) ++ paddedFoldTable (Fold91.row91 0)).drop 876).take 219 := by decide +kernel
private theorem vfFoldT5 : (FoldStream.dst.drop 1095).take 219 =
    ((paddedFoldTable (Fold91.row91 1) ++ paddedFoldTable (Fold91.row91 0)).drop 1095).take 219 := by decide +kernel
private theorem vfFoldT6 : (FoldStream.dst.drop 1314).take 219 =
    ((paddedFoldTable (Fold91.row91 1) ++ paddedFoldTable (Fold91.row91 0)).drop 1314).take 219 := by decide +kernel
private theorem vfFoldT7 : (FoldStream.dst.drop 1533).take 219 =
    ((paddedFoldTable (Fold91.row91 1) ++ paddedFoldTable (Fold91.row91 0)).drop 1533).take 219 := by decide +kernel
private theorem vfFoldT8 : (FoldStream.dst.drop 1752).take 219 =
    ((paddedFoldTable (Fold91.row91 1) ++ paddedFoldTable (Fold91.row91 0)).drop 1752).take 219 := by decide +kernel
private theorem vfFoldT9 : (FoldStream.dst.drop 1971).take 219 =
    ((paddedFoldTable (Fold91.row91 1) ++ paddedFoldTable (Fold91.row91 0)).drop 1971).take 219 := by decide +kernel
private theorem vfFoldT10 : (FoldStream.dst.drop 2190).take 219 =
    ((paddedFoldTable (Fold91.row91 1) ++ paddedFoldTable (Fold91.row91 0)).drop 2190).take 219 := by decide +kernel
private theorem vfFoldT11 : (FoldStream.dst.drop 2409).take 219 =
    ((paddedFoldTable (Fold91.row91 1) ++ paddedFoldTable (Fold91.row91 0)).drop 2409).take 219 := by decide +kernel
private theorem vfFoldT12 : (FoldStream.dst.drop 2628).take 219 =
    ((paddedFoldTable (Fold91.row91 1) ++ paddedFoldTable (Fold91.row91 0)).drop 2628).take 219 := by decide +kernel
private theorem vfFoldT13 : (FoldStream.dst.drop 2847).take 219 =
    ((paddedFoldTable (Fold91.row91 1) ++ paddedFoldTable (Fold91.row91 0)).drop 2847).take 219 := by decide +kernel
private theorem vfFoldT14 : (FoldStream.dst.drop 3066).take 219 =
    ((paddedFoldTable (Fold91.row91 1) ++ paddedFoldTable (Fold91.row91 0)).drop 3066).take 219 := by decide +kernel
private theorem vfFoldT15 : FoldStream.dst.drop 3285 =
    (paddedFoldTable (Fold91.row91 1) ++ paddedFoldTable (Fold91.row91 0)).drop 3285 := by decide +kernel
theorem vf_fold_bytes : FoldStream.dst = paddedFoldTable (Fold91.row91 1) ++ paddedFoldTable (Fold91.row91 0) :=
  m3_drop_step 0 219 vfFoldT0
    (m3_drop_step 219 219 vfFoldT1
    (m3_drop_step 438 219 vfFoldT2
    (m3_drop_step 657 219 vfFoldT3
    (m3_drop_step 876 219 vfFoldT4
    (m3_drop_step 1095 219 vfFoldT5
    (m3_drop_step 1314 219 vfFoldT6
    (m3_drop_step 1533 219 vfFoldT7
    (m3_drop_step 1752 219 vfFoldT8
    (m3_drop_step 1971 219 vfFoldT9
    (m3_drop_step 2190 219 vfFoldT10
    (m3_drop_step 2409 219 vfFoldT11
    (m3_drop_step 2628 219 vfFoldT12
    (m3_drop_step 2847 219 vfFoldT13
    (m3_drop_step 3066 219 vfFoldT14
    (vfFoldT15)))))))))))))))

private theorem vgJump {im : Image} {s : MachineState} {p : Word} {d : BitVec 21}
    (hf : fetch im s = some (.base (.JAL .x0 d))) (hp : s.pc + signExtend21 d = p) :
    Steps im s 1 1 (s.setPC p) := by
  have hs : ordinaryStep s (.base (.JAL .x0 d)) = some (s.setPC p) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, MachineState.setReg, hp]
  exact Steps.step hf hs (Steps.refl _)

set_option maxRecDepth 40000 in
theorem vf_fold_run {im : Image} (hga : CodeAt im 0x18c0#64 Vdp.glueACode) (hgb : CodeAt im 0x1fa0#64 Vdp.glueBCode)
    (hT : CodeAt im 0x2a44#64 FoldGen.tabCodeV)
    (s : MachineState) (hpc : s.pc = 0x18c0#64) (hx2 : s.getReg .x2 = W 0xfffcd0)
    (hD : DataAt VTape.descDisk 0xfffd00 s)
    (hz : ∀ k : Word, 0xff3c90 ≤ k.toNat → k.toNat < 0xff4a40 → s.getMem k = 0#64) :
    ∃ t, Steps im s 11312 16442 t ∧ t.pc = 0x1b98#64 ∧ t.getReg .x2 = Vdp.ptr 0 ∧
      DataAt (paddedFoldTable (Fold91.row91 1) ++ paddedFoldTable (Fold91.row91 0)) 0xff3c90 t ∧
      (∀ k : Word, (k.toNat < 0xff3c90 ∨ 0xff4a40 ≤ k.toNat) → t.getMem k = s.getMem k) := by
  have hmem : MEMORY_BYTES = 2 ^ 24 := rfl
  have hlen : VTape.descDisk.length = 40 := VTape.descDisk_length
  have lenO : (FoldGen.tabCells 7 43 FoldGen.descOdd).length = 388 := by
    rw [FoldGen.tabCells_length _ _ _ (by decide)]; rfl
  have lenE : (FoldGen.tabCells 6 54 FoldGen.descEven).length = 487 := by
    rw [FoldGen.tabCells_length _ _ _ (by decide)]; rfl
  have lenRO : (FoldGen.descOdd.flatMap (FoldGen.rowCells 7 43)).length = 387 := by
    rw [FoldGen.rows_length _ _ _ (by decide)]; rfl
  have lenRE : (FoldGen.descEven.flatMap (FoldGen.rowCells 6 54)).length = 486 := by
    rw [FoldGen.rows_length _ _ _ (by decide)]; rfl
  have stA := symRun_sound vgABlock hga s hpc (by simp only [vgABlock.res, Result.obligs, Oblig.all])
  let ua := vgABlock.res.toState s
  have hua_pc : ua.pc = 0x1fa0#64 := rfl
  have hua_mem : ∀ a, ua.getMem a = s.getMem a := SymState.memEq_of_nil (st := vgABlock.res.st) rfl s _
  have hua_2 : ua.getReg .x2 = W 0xfffcd0 := hx2
  have hc1 : CodeAt im 0x1fa0#64 (Vdp.glueBCode.take 3) := CodeAt.sub hgb 0 3 (by decide)
  have st1 := symRun_sound vgB1Block hc1 ua hua_pc (by simp only [vgB1Block.res, Result.obligs, Oblig.all])
  let u1 := vgB1Block.res.toState ua
  have hu1_pc : u1.pc = 0x1fac#64 := rfl
  have hu1_mem : ∀ a, u1.getMem a = s.getMem a := fun a =>
    (SymState.memEq_of_nil (st := vgB1Block.res.st) rfl ua _ a).trans (hua_mem a)
  have hu1_2 : u1.getReg .x2 = W 0xfffcd0 := hua_2
  have hua_10 : ua.getReg .x10 = W 0xff4000 := rfl
  have hu1_10 : u1.getReg .x10 = W 0xff3c90 := by
    simp only [u1, Result.toState, SymState.toState_getReg, vgB1Block.res, RegFile.get, E.eval, BinOp.eval]
    rw [hua_10]; rfl
  have hu1_12 : u1.getReg .x12 = W 42 := rfl
  have hu1_13 : u1.getReg .x13 = W 7 := rfl
  have hu1_30 : u1.getReg .x30 = W 32768 := rfl
  have hu1_31 : u1.getReg .x31 = W 72 := rfl
  have hf1 : fetch im u1 = some (.base (.JAL .x1 2712#21)) := by
    rw [CodeAt.fetch_at hgb 3 0x299000ef#32 rfl u1 (by rw [hu1_pc]; rfl)]; rfl
  have hj1 := FoldGen.BootNtt.Steps.of_jal_reg hf1
  let u2 := (u1.setReg .x1 (u1.pc + 4#64)).setPC (u1.pc + signExtend21 2712#21)
  have hu2_pc : u2.pc = 0x2a44#64 := by show u1.pc + signExtend21 2712#21 = _; rw [hu1_pc]; rfl
  have hu2_reg : ∀ x, x ≠ .x1 → u2.getReg x = u1.getReg x := fun x hx => by
    simp only [u2, MachineState.getReg_setPC]; exact MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hx)
  have hu2_ra : u2.getReg .x1 = 0x1fb0#64 := by
    simp only [u2, MachineState.getReg_setPC]; rw [MachineState.getReg_setReg_eq (by decide), hu1_pc]; rfl
  have hu2_mem : ∀ a, u2.getMem a = s.getMem a := fun a => hu1_mem a
  have hdescO : ∀ i < 9, (u2.getHalfword (W (0xfffd00 + 2 * i))).toNat = FoldGen.descOdd.getD i 0 := by
    intro i hi
    have e0 : u2.getHalfword (W (0xfffd00 + 2 * i)) = s.getHalfword (W (0xfffd00 + 2 * i)) := by
      unfold MachineState.getHalfword; rw [hu2_mem]
    rw [e0, FoldGen.half_of_dataAt hD (by decide) (by rw [hlen]; decide) i (by rw [hlen]; omega), vf_desc_odd i hi]
  obtain ⟨u3, hr3, hu3_pc, hw3, hu3_10, hu3_2, hu3_pres⟩ :=
    FoldGen.tab_runV hT (m := 7) (w := 43) (base := 0xff3c90) (dp := 0xfffd00) (ds := FoldGen.descOdd) (by decide)
      (by decide) (by decide) rfl (by decide) (by decide) (by decide) (by decide) (by decide) u2 hu2_pc
      (by rw [hu2_reg .x2 (by decide),hu1_2];rfl) ((hu2_reg .x10 (by decide)).trans hu1_10)
      ((hu2_reg .x12 (by decide)).trans hu1_12) ((hu2_reg .x13 (by decide)).trans hu1_13)
      ((hu2_reg .x30 (by decide)).trans hu1_30) ((hu2_reg .x31 (by decide)).trans hu1_31) hdescO
  have hu3_pc' : u3.pc = 0x1fb0#64 := by rw [hu3_pc, hu2_ra]; rfl
  have hc2 : CodeAt im 0x1fb0#64 ((Vdp.glueBCode.drop 4).take 3) := CodeAt.sub hgb 4 3 (by decide)
  have st2 := symRun_sound vgB2Block hc2 u3 hu3_pc' (by simp only [vgB2Block.res, Result.obligs, Oblig.all])
  let u4 := vgB2Block.res.toState u3
  have hu4_pc : u4.pc = 0x1fbc#64 := rfl
  have hu4_mem : ∀ a, u4.getMem a = u3.getMem a := SymState.memEq_of_nil (st := vgB2Block.res.st) rfl u3 _
  have hu4_2 : u4.getReg .x2 + 48#64 = W 0xfffd12 := hu3_2
  have hu4_10 : u4.getReg .x10 = W 0xff42a0 := by
    simp only [u4, Result.toState, SymState.toState_getReg, vgB2Block.res, RegFile.get, E.eval, BinOp.eval]
    rw [hu3_10]; rfl
  have hu4_12 : u4.getReg .x12 = W 53 := rfl
  have hu4_13 : u4.getReg .x13 = W 6 := rfl
  have hu4_30 : u4.getReg .x30 = W 32768 :=
    (hu3_pres .x30 (by decide)).trans ((hu2_reg .x30 (by decide)).trans hu1_30)
  have hu4_31 : u4.getReg .x31 = W 72 :=
    (hu3_pres .x31 (by decide)).trans ((hu2_reg .x31 (by decide)).trans hu1_31)
  have hf2 : fetch im u4 = some (.base (.JAL .x1 2696#21)) := by
    rw [CodeAt.fetch_at hgb 7 0x289000ef#32 rfl u4 (by rw [hu4_pc]; rfl)]; rfl
  have hj2 := FoldGen.BootNtt.Steps.of_jal_reg hf2
  let u5 := (u4.setReg .x1 (u4.pc + 4#64)).setPC (u4.pc + signExtend21 2696#21)
  have hu5_pc : u5.pc = 0x2a44#64 := by show u4.pc + signExtend21 2696#21 = _; rw [hu4_pc]; rfl
  have hu5_reg : ∀ x, x ≠ .x1 → u5.getReg x = u4.getReg x := fun x hx => by
    simp only [u5, MachineState.getReg_setPC]; exact MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hx)
  have hu5_ra : u5.getReg .x1 = 0x1fc0#64 := by
    simp only [u5, MachineState.getReg_setPC]; rw [MachineState.getReg_setReg_eq (by decide), hu4_pc]; rfl
  have hu5_mem : ∀ a, u5.getMem a = u3.getMem a := fun a => hu4_mem a
  have hdescE : ∀ i < 9, (u5.getHalfword (W (0xfffd12 + 2 * i))).toNat = FoldGen.descEven.getD i 0 := by
    intro i hi
    have e0 : u5.getHalfword (W (0xfffd12 + 2 * i)) = s.getHalfword (W (0xfffd00 + 2 * (9 + i))) := by
      rw [show 0xfffd12 + 2 * i = 0xfffd00 + 2 * (9 + i) by omega]
      have e1 : u5.getHalfword (W (0xfffd00 + 2 * (9 + i))) = u3.getHalfword (W (0xfffd00 + 2 * (9 + i))) := by
        unfold MachineState.getHalfword; rw [hu5_mem]
      rw [e1, hw3.half (by omega) (by omega) (Or.inr (by rw [lenRO] <;> omega))]
      unfold MachineState.getHalfword; rw [hu2_mem]
    rw [e0, FoldGen.half_of_dataAt hD (by decide) (by rw [hlen]; decide) (9 + i) (by rw [hlen]; omega),
      vf_desc_even i hi]
  obtain ⟨u6, hr6, hu6_pc, hw6, -, hu6_2, -⟩ :=
    FoldGen.tab_runV hT (m := 6) (w := 54) (base := 0xff42a0) (dp := 0xfffd12) (ds := FoldGen.descEven) (by decide)
      (by decide) (by decide) rfl (by decide) (by decide) (by decide) (by decide) (by decide) u5 hu5_pc
      (by rw [hu5_reg .x2 (by decide),hu4_2]) ((hu5_reg .x10 (by decide)).trans hu4_10)
      ((hu5_reg .x12 (by decide)).trans hu4_12) ((hu5_reg .x13 (by decide)).trans hu4_13)
      ((hu5_reg .x30 (by decide)).trans hu4_30) ((hu5_reg .x31 (by decide)).trans hu4_31) hdescE
  have hu6_pc' : u6.pc = 0x1fc0#64 := by rw [hu6_pc, hu5_ra]; rfl
  have hf3 : fetch im u6 = some (.base (.JAL .x0 2096088#21)) := by
    rw [CodeAt.fetch_at hgb 8 0xbd9ff06f#32 rfl u6 (by rw [hu6_pc']; rfl)]; rfl
  have hj3 : Steps im u6 1 1 (u6.setPC 0x1b98#64) := vgJump hf3 (by rw [hu6_pc']; rfl)
  have hm6 : ∀ k, (u6.setPC 0x1b98#64).getMem k = u6.getMem k := fun _ => MachineState.getMem_setPC
  -- Yukon EV (idea: ty-perbole, submission e4c66d28): the generator no longer stores the pad cell after each table;
  -- the odd pad (0xff429c) and both even pads (0xff4a38, 0xff4a3c) keep their initial zero (`hz`).
  have z0 : FoldGen.w32 u6 (0xff3c90 + 4 * 387) = 0 := by
    rw [hw6.out (0xff3c90 + 4 * 387) (by omega) (by omega) (Or.inl (by omega)),
      FoldGen.w32_congr hu5_mem,
      hw3.out (0xff3c90 + 4 * 387) (by omega) (by omega) (Or.inr (by rw [lenRO] <;> omega)),
      FoldGen.w32_congr hu2_mem, FoldGen.w32_def s (by omega) (by omega),
      hz (W (0xff3c90 + 4 * 387 - (0xff3c90 + 4 * 387) % 8)) (by decide) (by decide)]
    all_goals rfl
  have z1 : FoldGen.w32 u6 (0xff42a0 + 4 * 486) = 0 := by
    rw [hw6.out (0xff42a0 + 4 * 486) (by omega) (by omega) (Or.inr (by rw [lenRE] <;> omega)),
      FoldGen.w32_congr hu5_mem,
      hw3.out (0xff42a0 + 4 * 486) (by omega) (by omega) (Or.inr (by rw [lenRO] <;> omega)),
      FoldGen.w32_congr hu2_mem, FoldGen.w32_def s (by omega) (by omega),
      hz (W (0xff42a0 + 4 * 486 - (0xff42a0 + 4 * 486) % 8)) (by decide) (by decide)]
    all_goals rfl
  have z2 : FoldGen.w32 u6 (0xff42a0 + 4 * 487) = 0 := by
    rw [hw6.out (0xff42a0 + 4 * 487) (by omega) (by omega) (Or.inr (by rw [lenRE] <;> omega)),
      FoldGen.w32_congr hu5_mem,
      hw3.out (0xff42a0 + 4 * 487) (by omega) (by omega) (Or.inr (by rw [lenRO] <;> omega)),
      FoldGen.w32_congr hu2_mem, FoldGen.w32_def s (by omega) (by omega),
      hz (W (0xff42a0 + 4 * 487 - (0xff42a0 + 4 * 487) % 8)) (by decide) (by decide)]
    all_goals rfl
  have cellsO : ∀ g < (FoldGen.tabCells 7 43 FoldGen.descOdd).length,
      FoldGen.w32 (u6.setPC 0x1b98#64) (0xff3c90 + 4 * g) = (FoldGen.tabCells 7 43 FoldGen.descOdd).getD g 0 := by
    intro g hg
    rw [lenO] at hg
    rw [FoldGen.w32_congr hm6]
    unfold FoldGen.tabCells
    rw [List.getD_eq_getElem?_getD]
    by_cases hg' : g < 387
    · rw [List.getElem?_append_left (by rw [lenRO]; exact hg'), ← List.getD_eq_getElem?_getD,
        hw6.out (0xff3c90 + 4 * g) (by omega) (by omega) (Or.inl (by omega)), FoldGen.w32_congr hu5_mem]
      exact hw3.cells g (by rw [lenRO]; exact hg')
    · have h7 : g = 387 := by omega
      subst h7
      rw [List.getElem?_append_right (by rw [lenRO] <;> omega), lenRO]
      simp only [Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
      exact z0
  have cellsE : ∀ g < (FoldGen.tabCells 6 54 FoldGen.descEven ++ [0]).length,
      FoldGen.w32 (u6.setPC 0x1b98#64) (0xff42a0 + 4 * g) = (FoldGen.tabCells 6 54 FoldGen.descEven ++ [0]).getD g 0 := by
    intro g hg
    rw [List.length_append, lenE] at hg
    rw [FoldGen.w32_congr hm6]
    unfold FoldGen.tabCells
    rw [List.append_assoc, List.getD_eq_getElem?_getD]
    by_cases hg' : g < 486
    · rw [List.getElem?_append_left (by rw [lenRE]; exact hg'), ← List.getD_eq_getElem?_getD]
      exact hw6.cells g (by rw [lenRE]; exact hg')
    · rw [List.getElem?_append_right (by rw [lenRE] <;> omega), lenRE]
      have h7 : g = 486 ∨ g = 487 := by simp at hg; omega
      rcases h7 with h7 | h7 <;> subst h7
      · simpa using z1
      · simpa using z2
  have dO : DataAt (paddedFoldTable (Fold91.row91 1)) 0xff3c90 (u6.setPC 0x1b98#64) := by
    rw [← FoldGen.tabWords_odd1]
    exact FoldGen.dataAt_of_cells cellsO (by decide) (by rw [lenO]; decide)
  have dE : DataAt (paddedFoldTable (Fold91.row91 0)) 0xff42a0 (u6.setPC 0x1b98#64) := by
    rw [← FoldGen.tabWords_even]
    exact FoldGen.dataAt_of_cells cellsE (by decide) (by rw [List.length_append, lenE]; decide)
  have lpO : (paddedFoldTable (Fold91.row91 1)).length = 1552 := by
    rw [← FoldGen.tabWords_odd1, FoldGen.wordsLE_length', FoldGen.pairWords_length, lenO] <;> rfl
  have sp : u6.getReg .x2 = Vdp.ptr 0 := by
    rw [← BitVec.add_sub_cancel (u6.getReg .x2) 48#64,hu6_2]
    rfl
  refine ⟨u6.setPC 0x1b98#64, Steps.of_eq (((((((stA.trans st1).trans hj1).trans hr3).trans st2).trans hj2).trans hr6).trans hj3)
    (by decide) (by decide), rfl, sp, NttBoot.joinData dO dE (by rw [lpO]) (by rw [lpO]), ?_⟩
  intro k hk
  rw [hm6, hw6.keys k (by rw [lenRE]; omega), hu5_mem, hw3.keys k (by rw [lenRO]; omega), hu2_mem]

/-! Yukon C16 (idea: RKursatV, submission 979dcf0d (change 16)): the entry stub at 0x223c copies the op table from
the disk (through sp+48) to 0xfc0..0x1000 before start-up rewrites the data; sp ends at 0xfffcd0. -/

private def stubCut (k n : Nat) : List (BitVec 32) := (stubCode.drop k).take n

private theorem codeAt_stubCut (k n : Nat) (h : k + n ≤ 8) (p : Word)
    (hp : 0x220c#64 + BitVec.ofNat 64 (4 * k) = p) : CodeAt verifyImage p (stubCut k n) := by
  have hc := CodeAt.sub codeAt_stub k n h
  rwa [hp] at hc

shrincs_block stubHead := symRun {} (stubCut 0 2) 0x220c#64 2
shrincs_block stubBody := symRun {} (stubCut 2 5) 0x2214#64 5
shrincs_block stubJump := symRun {} (stubCut 7 1) 0x2228#64 1

private theorem stub_body (s : MachineState) (k : Nat) (hk : k < 8)
    (hpc : s.pc = 0x2214#64) (h2 : s.getReg .x2 = BitVec.ofNat 64 (0xfffc90 + 8 * k))
    (h28 : s.getReg .x28 = BitVec.ofNat 64 (0xfc0 + 8 * k)) (h6 : s.getReg .x6 = 0x1000#64) :
    ∃ t, Steps verifyImage s 5 5 t ∧ t.pc = (if k = 7 then 0x2228#64 else 0x2214#64) ∧
      t.getReg .x2 = BitVec.ofNat 64 (0xfffc90 + 8 * (k + 1)) ∧
      t.getReg .x28 = BitVec.ofNat 64 (0xfc0 + 8 * (k + 1)) ∧
      RegsPreserved [.x2, .x7, .x28] s t ∧
      ∀ a, t.getMem a = if a = BitVec.ofNat 64 (0xfc0 + 8 * k) then
        s.getMem (BitVec.ofNat 64 (0xfffcc0 + 8 * k)) else s.getMem a := by
  have a2 : s.getReg .x2 + 48#64 = BitVec.ofNat 64 (0xfffcc0 + 8 * k) := by
    rw [h2,bv_ofNat_add _ 48];exact congrArg _ (by omega)
  have a28 : s.getReg .x28 + 0#64 = BitVec.ofNat 64 (0xfc0 + 8 * k) := by rw [BitVec.add_zero, h28]
  have hobl : stubBody.res.obligs s := by
    simp only [Result.obligs, stubBody.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, a2, a28]
    exact ⟨ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers.accessValid_of_align8 (by omega) (by unfold MEMORY_BYTES; omega),
      ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers.accessValid_of_align8 (by omega) (by unfold MEMORY_BYTES; omega)⟩
  let t := stubBody.res.toState s
  have ht : Steps verifyImage s 5 5 t := symRun_sound stubBody (codeAt_stubCut 2 5 (by decide) _ (by decide)) s hpc hobl
  have b2 : t.getReg .x2 = BitVec.ofNat 64 (0xfffc90 + 8 * (k + 1)) := by
    change s.getReg .x2 + 8#64 = _
    rw [h2, show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add]
    exact congrArg _ (by omega)
  have b28 : t.getReg .x28 = BitVec.ofNat 64 (0xfc0 + 8 * (k + 1)) := by
    change s.getReg .x28 + 8#64 = _
    rw [h28, show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add]
    exact congrArg _ (by omega)
  refine ⟨t, ht, ?_, b2, b28, SymState.regsPreserved rfl s _, ?_⟩
  · change (if (s.getReg .x28 + 8#64 != s.getReg .x6) = true then 0x2214#64 else 0x2228#64) = _
    rw [h28, h6, show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_add]
    by_cases h7 : k = 7
    · rw [if_pos h7, h7]; rfl
    · rw [if_neg h7, if_pos]
      rw [bne_iff_ne]
      intro e
      have h' := congrArg BitVec.toNat e
      rw [bv_ofNat_toNat_of_lt (by omega)] at h'
      change _ = 4096 at h'
      omega
  · intro a
    simp only [t, Result.toState_getMem, stubBody.res, memEval, Addr.eval, BinOp.eval, E.eval, a28, a2]

private theorem stub_loop (s : MachineState) (hpc : s.pc = 0x2214#64)
    (h2 : s.getReg .x2 = BitVec.ofNat 64 (0xfffc90 + 8 * 0))
    (h28 : s.getReg .x28 = BitVec.ofNat 64 (0xfc0 + 8 * 0)) (h6 : s.getReg .x6 = 0x1000#64) :
    ∀ k ≤ 8, ∃ t, Steps verifyImage s (5 * k) (5 * k) t ∧
      t.pc = (if k = 8 then 0x2228#64 else 0x2214#64) ∧
      t.getReg .x2 = BitVec.ofNat 64 (0xfffc90 + 8 * k) ∧ t.getReg .x28 = BitVec.ofNat 64 (0xfc0 + 8 * k) ∧
      RegsPreserved [.x2, .x7, .x28] s t ∧ MemEqOutside [(0xfc0, 0x1000)] s t ∧
      ∀ i < k, t.getMem (BitVec.ofNat 64 (0xfc0 + 8 * i)) = s.getMem (BitVec.ofNat 64 (0xfffcc0 + 8 * i)) := by
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨s, Steps.refl s, by rw [if_neg (by decide)]; exact hpc, h2, h28, fun _ _ => rfl,
      MemEqOutside.refl _ s, fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ k ih =>
    intro hk
    obtain ⟨u, hst, hp, h2u, h28u, hreg, hm, hl⟩ := ih (by omega)
    rw [if_neg (by omega)] at hp
    obtain ⟨t, hst', hp', h2t, h28t, hreg', hmem⟩ :=
      stub_body u k (by omega) hp h2u h28u ((hreg .x6 (by decide)).trans h6)
    have hsrc (j : Nat) (hj : j < 8) : u.getMem (BitVec.ofNat 64 (0xfffcc0 + 8 * j)) =
        s.getMem (BitVec.ofNat 64 (0xfffcc0 + 8 * j)) := by
      apply hm
      intro r hr
      simp only [List.mem_singleton] at hr
      subst r
      refine .inr ?_
      show 0x1000 ≤ (BitVec.ofNat 64 (0xfffcc0 + 8 * j)).toNat
      rw [bv_ofNat_toNat_of_lt (by omega)]
      omega
    have hm' : MemEqOutside [(0xfc0, 0x1000)] u t := by
      intro a ha
      have hout : a.toNat < 0xfc0 ∨ 0x1000 ≤ a.toNat := ha _ List.mem_cons_self
      rw [hmem, if_neg]
      intro he
      rw [he, bv_ofNat_toNat_of_lt (by omega)] at hout
      omega
    refine ⟨t, (hst.trans hst').of_eq (by omega) (by omega), ?_, h2t, h28t,
      hreg.trans hreg' (fun _ h => h) (fun _ h => h), hm.trans hm', ?_⟩
    · rw [hp']
      by_cases h7 : k = 7
      · rw [if_pos h7, if_pos (by omega)]
      · rw [if_neg h7, if_neg (by omega)]
    · intro i hi
      rw [hmem]
      by_cases he : i = k
      · rw [he, if_pos rfl, hsrc k (by omega)]
      · have hne : BitVec.ofNat 64 (0xfc0 + 8 * i) ≠ BitVec.ofNat 64 (0xfc0 + 8 * k) := by
          intro e
          have h' := congrArg BitVec.toNat e
          rw [bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at h'
          omega
        rw [if_neg hne]
        exact hl i (by omega)

private theorem tableDisk_words : ∀ i : Fin 8,
    bytesToWordLE ((tableDisk.drop (8 * i.val)).take 8) = opWords.getD i.val 0 := by
  decide +kernel

theorem stub_run (s : MachineState) (hpc : s.pc = 0x220c#64) (h2 : s.getReg .x2 = BitVec.ofNat 64 0xfffc90)
    (hd : DataAt tableDisk 0xfffcc0 s) :
    ∃ t, Steps verifyImage s 43 43 t ∧ t.pc = 0x18c0#64 ∧ t.getReg .x2 = BitVec.ofNat 64 0xfffcd0 ∧
      RegsPreserved [.x2, .x6, .x7, .x28] s t ∧ MemEqOutside [(0xfc0, 0x1000)] s t ∧ TableAt t := by
  let u := stubHead.res.toState s
  have hu : Steps verifyImage s 2 2 u := symRun_sound stubHead (codeAt_stubCut 0 2 (by decide) _ (by decide)) s hpc trivial
  have hru : RegsPreserved [.x6, .x28] s u := SymState.regsPreserved rfl s _
  obtain ⟨v, hsv, hpv, h2v, _, hrv, hmv, hlv⟩ := stub_loop u rfl ((hru .x2 (by decide)).trans h2) rfl rfl 8 le_rfl
  rw [if_pos rfl] at hpv
  let t := stubJump.res.toState v
  have ht : Steps verifyImage v 1 1 t := symRun_sound stubJump (codeAt_stubCut 7 1 (by decide) _ (by decide)) v hpv trivial
  have hrt : RegsPreserved [] v t := SymState.regsPreserved rfl v _
  refine ⟨t, ((hu.trans hsv).trans ht).of_eq rfl rfl, rfl, (hrt .x2 (by decide)).trans h2v,
    (hru.trans (c := [.x2, .x6, .x7, .x28]) hrv (by decide) (by decide)).trans hrt (fun _ h => h) (by decide),
    fun a ha => (show t.getMem a = v.getMem a from rfl).trans (hmv a ha), ?_⟩
  intro i hi
  change v.getMem _ = _
  rw [hlv i hi]
  change s.getMem _ = _
  rw [hd i (by rw [tableDisk_length]; omega)]
  exact tableDisk_words ⟨i, hi⟩

shrincs_block shortEntry := symRun {} [0x20c010ef#32] VF_PC_vf_start 1

theorem verify_start_init (msg : Message) (pk : PublicKey) (sig : Bytes 2754) :
    let s := initialState vfSub .verify (msg, pk, sig)
    ∃ t, Steps verifyImage s 99924 105054 t ∧ t.pc = VF_PC_unpack_sig ∧
      t.getReg .x1 = 0x1004#64 ∧ t.getReg .x2 = BitVec.ofNat 64 STACK_TOP ∧
      PkInMem t pk ∧ MsgInMem t msg ∧ readBuffer t 80 2754 = sig ∧ RodataAt t ∧ TableAt t ∧
      ∀ a : Word, 2834 ≤ a.toNat → a.toNat < 0xfe05f0 → (a.toNat < 0xfc0 ∨ 0x1000 ≤ a.toNat) →
        t.getMem a = 0 := by
  intro s
  obtain ⟨hpc, hr0, hpk, hmsg, hsig, hro, hzero0⟩ := verify_init msg pk sig
  let u0 := shortEntry.res.toState s
  have he := symRun_sound shortEntry codeAt_entry s hpc
    (by simp [Result.obligs, shortEntry.res, Oblig.all])
  obtain ⟨dr,body⟩ := DpBoot.split_data hro (b:=0xfffcc0) (by rw [rowDisk_length]) (by rw [rowDisk_length])
  obtain ⟨dtab, dold⟩ := DpBoot.split_data body (b := 0xfffd00) (by rw [tableDisk_length])
    (by rw [tableDisk_length])
  obtain ⟨u, hsu, hpu, hr, hru, hmu, htab⟩ := stub_run u0 rfl hr0 dtab
  have hmem (a : Word) (h : a.toNat < 0xfc0 ∨ 0x1000 ≤ a.toNat) : u.getMem a = s.getMem a :=
    hmu a (by simpa using h)
  have hzero (a : Word) (lo : 2834 ≤ a.toNat) (hi : a.toNat < diskBase) (out : a.toNat < 0xfc0 ∨ 0x1000 ≤ a.toNat) :
      u.getMem a = 0 := (hmem a out).trans (hzero0 a lo hi)
  have blank : Vdp.Blank u := by
    intro a ha hb
    apply hzero
    · rw [W,bv_ofNat_toNat_of_lt (by omega)];omega
    · rw [W,bv_ofNat_toNat_of_lt (by omega)];unfold diskBase;omega
    · rw [W,bv_ofNat_toNat_of_lt (by omega)];omega
  have packet : DataAt (VTape.descDisk ++ RankBoot.vsgCompact) 0xfffd00 u := by
    intro i hi
    have hl : (VTape.descDisk ++ RankBoot.vsgCompact).length = 765 := oldDisk_length
    rw [hmem _ (.inr (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega))]
    exact dold i hi
  obtain ⟨desc,ranks⟩ := DpBoot.split_data (b := 0xfffd28) packet
    (by rw [VTape.descDisk_length]) (by rw [VTape.descDisk_length])
  have zf : ∀ k : Word, 0xff3c90 ≤ k.toNat → k.toNat < 0xff4a40 → u.getMem k = 0#64 := by
    intro k l h
    exact hzero k (by omega) (by unfold diskBase; omega) (.inr (by omega))
  obtain ⟨w,uw,wp,w2,load,wf⟩ := vf_fold_run glueA_at glueB_at tab_at u hpu hr desc zf
  have stream : Vdp.Stream w := by
    intro i hi
    have rows : DataAt rowDisk 0xfffc90 w := by
      apply Vdp.keep_data dr _ (by rw [rowDisk_length];decide)
      intro x hx _
      unfold diskBase at hx
      exact (wf x (.inr (by omega))).trans (hmem x (.inr (by omega)))
    exact FoldGen.half_of_dataAt rows (by decide) (by rw [rowDisk_length];decide) i
      (by rw [rowDisk_length];omega)
  have clean : RankBoot.CwGen.Clean w 0xffcf80 := by
    intro i _ lo hi
    unfold RankBoot.read MachineState.getWord32
    have hz (a : Word) (l : 0xff4a40 ≤ a.toNat) (u' : a.toNat < diskBase) : w.getMem a = 0 :=
      (wf a (.inr l)).trans (hzero a (by omega) u' (.inr (by omega)))
    rw [hz _ (by rw [alignToDword_toNat,W,bv_ofNat_toNat_of_lt (by omega)];omega)
      (by rw [alignToDword_toNat,W,bv_ofNat_toNat_of_lt (by omega)];unfold diskBase;omega)]
    simp [extractWord32]
  have fresh : Vdp.Blank w := fun q hq hlt =>
    (wf (W q) (.inl (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega))).trans (blank q hq hlt)
  have packed : DataAt RankBoot.vsgCompact 0xfffd28 w := by
    apply Vdp.keep_data ranks _ (by rw [RankBoot.vsgCompact_len]; decide)
    intro x lo _
    exact wf x (.inr (by omega))
  have load' : DataAt FoldStream.dst 0xff3c90 w := by rw [vf_fold_bytes]; exact load
  obtain ⟨t,ht,hentry,hra,hsp,data,frame⟩ :=
    Vdp.restore (Vdp.schedule vdp_at glueA_at glueB_at handoff_at prepA_at prepB_at headH_at patchA_at patchB_at mid_at fin_at early_at late_at hj_at)
      (s := w) wp stream w2 clean fresh load' packed
  have hs : MemEqOutside [(0xfe05f0,0x1000000)] u t := by
    intro a ha
    have before : t.getMem a = w.getMem a := frame a ha
    simp at ha
    exact before.trans (wf a (by omega))
  have eq (a : Word) (h : a.toNat < 0xfe05f0) : t.getMem a = u.getMem a :=
    hs a (by simp [h])
  have eqs (a : Word) (h : a.toNat < 0xfc0) : t.getMem a = s.getMem a :=
    (eq a (by omega)).trans (hmem a (.inl h))
  have hsu' : MemEqOutside [(0xfe05f0,0x1000000), (0xfc0, 0x1000)] s t := by
    intro a ha
    have h1 := ha _ List.mem_cons_self
    have h2 := ha (0xfc0, 0x1000) (by simp)
    exact (hs a (by simpa using h1)).trans (hmem a h2)
  refine ⟨t,((he.trans hsu).trans uw).trans ht,hentry,hra,hsp,
    ⟨(eqs _ (by decide)).trans hpk.1,(eqs _ (by decide)).trans hpk.2⟩,?_,?_,?_,?_,?_⟩
  · intro i hi
    have l : (BitVec.ofNat 64 (48+8*i)).toNat < 0xfc0 := by
      rw [bv_ofNat_toNat_of_lt (by omega)]
      omega
    exact (eqs _ l).trans (hmsg i hi)
  · exact (vdp_keep_sig hsu' (by simp) (by simp)).trans hsig
  · unfold RodataAt
    rw [DpBoot.original]
    exact data
  · intro i hi
    rw [eq _ (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega)]
    exact htab i hi
  · intro a lo hi out
    exact (eq a hi).trans (hzero a lo (by unfold diskBase;omega) out)

end Survive
end ShrincsGolfCandidate.S2769.Machine
