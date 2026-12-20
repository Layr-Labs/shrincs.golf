-- Modified 2026-12-19 (Yukon, C15: one field loop serves the unpacker's 133 chain fields, top quotient and four carried quotients, and the code behind it moves down 61 words; idea: RKursatV, submission 979dcf0d (change 15)): verify 9,556 -> 9,312 B, VF_OWN +78
-- Modified 2026-12-19 (Yukon, TL: the verifier fold's ten unrolled tree-word stores become a 3-word loop and the fold tail and boot code shift up 7 words; idea: RKursatV, submission 0ba8e4cd): verify 9,584 -> 9,556 B, VF_OWN +80
-- Modified 2026-12-19 (Yukon, RL: verifier relink, 14 nop words dropped and every jump across them re-encoded; ours): verify 9,640 -> 9,584 B, VF_OWN -18
-- Modified 2026-12-19 (Yukon, CL-b: the fold's 26 freed words are cashed, the code behind them moves up 0x68 bytes; idea: RKursatV, submission 0ba8e4cd): the late block at fold 174; addresses -0x68
-- Modified 2026-12-19 (Yukon, #7b: the row routine falls into the quad loop and the plain copy loop; the bulk copy and the `jal x3`/`jalr x3` pair go; idea: RKursatV, submission 0ba8e4cd): the start-up takes 12436 more steps
-- Modified 2026-12-19 (Yukon, F10h: the tail unpacker's last 17 words fill the verifier fold's two dead holes; idea: RKursatV, submission 0ba8e4cd): `early_at`, `late_at`; the start-up takes 2 more steps
-- Modified 2026-12-19 (Yukon, F10 cash: the fold-table generator moves into the fold's free words at 0x2e4c; idea: RKursatV, submission 0ba8e4cd)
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

private theorem vdp_at : CodeAt verifyImage VF_PC_boot Vdp.synthCode := by
  have code : bootWords = Vdp.synthCode := by decide +kernel
  rw [← code]
  exact codeAt_boot

/-- Yukon V-t: the generator glue sits in the packed-key routine's dead words 8..16 (0x20d4) and in
`bgs_verify`'s dead words 218..221 (0x1960); the generator itself is at 0x33bc. -/
private theorem glueB_at : CodeAt verifyImage 0x20d4 Vdp.glueBCode := by
  have link := CodeAt.sub codeAt_routines 1015 9 (by rw [routineWords_length]; decide)
  rw [show (routineWords.drop 1015).take 9 = Vdp.glueBCode by decide +kernel] at link
  exact link

private theorem glueA_at : CodeAt verifyImage 0x1960 Vdp.glueACode := by
  have link := CodeAt.sub codeAt_routines 538 4 (by rw [routineWords_length]; decide)
  rw [show (routineWords.drop 538).take 4 = Vdp.glueACode by decide +kernel] at link
  exact link

private theorem tab_at : CodeAt verifyImage 0x2de4 FoldGen.tabCode := by
  have h := codeAt_tab
  rw [show VTape.tabWords = FoldGen.tabCode by decide] at h
  exact h

/-- Yukon F10h (idea: RKursatV, submission 0ba8e4cd): the unpacker's last blocks in the fold's dead words. -/
private theorem early_at : CodeAt verifyImage 0x2bd8 RankBoot.Tail.vearlyCode := by
  have g := CodeAt.sub codeAt_fold 0 5 (by rw [foldWords_length] <;> decide)
  rwa [show (foldWords.drop 0).take 5 = RankBoot.Tail.vearlyCode by decide +kernel,
    show VF_PC_fold + BitVec.ofNat 64 (4 * 0) = 0x2bd8 from rfl] at g

private theorem late_at : CodeAt verifyImage 0x2e54 RankBoot.Tail.vlateCode := by
  have g := CodeAt.sub codeAt_fold 159 14 (by rw [foldWords_length] <;> decide)
  rwa [show (foldWords.drop 159).take 14 = RankBoot.Tail.vlateCode by decide +kernel,
    show VF_PC_fold + BitVec.ofNat 64 (4 * 159) = 0x2e54 from rfl] at g

/-- Yukon #8 cash 2 (idea: RKursatV, submission 0ba8e4cd): the last block and the handoff jump sit in the
packed root's words 75..82 (0x21e0). -/
private theorem fin_at : CodeAt verifyImage 0x21e0 RankBoot.Tail.vendCode := by
  have link := CodeAt.sub codeAt_routines 1082 7 (by rw [routineWords_length] <;> decide)
  rw [show (routineWords.drop 1082).take 7 = RankBoot.Tail.vendCode by decide +kernel] at link
  exact link

private theorem hj_at : CodeAt verifyImage 0x21fc Vdp.handoffJCode := by
  have link := CodeAt.sub codeAt_routines 1089 1 (by rw [routineWords_length] <;> decide)
  rw [show (routineWords.drop 1089).take 1 = Vdp.handoffJCode by decide +kernel] at link
  exact link

/-- Yukon #8 cash (idea: RKursatV, submission 0ba8e4cd): the tail unpacker's spread/fill block sits in the merge
routine's words 121..132 (0x1fc4). -/
private theorem mid_at : CodeAt verifyImage 0x1fc4 RankBoot.Tail.vmidCode := by
  have link := CodeAt.sub codeAt_routines 947 12 (by rw [routineWords_length]; decide)
  rw [show (routineWords.drop 947).take 12 = RankBoot.Tail.vmidCode by decide +kernel] at link
  exact link

/-- Yukon V13 (RKursatV, submission b9562a43): the boot handoff and the tape set-up words sit in
`bgs_verify`'s dead words 182..185 and 218..221. -/
private theorem handoff_at : CodeAt verifyImage 0x18d0 Vdp.handoffCode := by
  have link := CodeAt.sub codeAt_routines 502 4 (by rw [routineWords_length]; decide)
  rw [show (routineWords.drop 502).take 4 = Vdp.handoffCode by decide +kernel] at link
  exact link

/-- Yukon V14 (RKursatV, submission b9562a43): six prepare words sit in `ht_verify`'s dead words 177..180
and 214..217, chained by jumps. -/
private theorem prepA_at : CodeAt verifyImage 0x1c70 Vdp.prepACode := by
  have link := CodeAt.sub codeAt_routines 734 4 (by rw [routineWords_length]; decide)
  rw [show (routineWords.drop 734).take 4 = Vdp.prepACode by decide +kernel] at link
  exact link

private theorem prepB_at : CodeAt verifyImage 0x1d04 Vdp.prepBCode := by
  have link := CodeAt.sub codeAt_routines 771 4 (by rw [routineWords_length]; decide)
  rw [show (routineWords.drop 771).take 4 = Vdp.prepBCode by decide +kernel] at link
  exact link

/-- Yukon VC (ours; the patched-constant approach follows RKursatV, submission b9562a43): the tail unpacker's patch block sits in words
51..57 of `CODE_decode_hmsg_fields` (routine words 192..198), its first decoder argument and jump back in the two NOPs
at routine words 223..224. -/
private theorem patchA_at : CodeAt verifyImage 0x13f8 RankBoot.Tail.patchA := by
  have link := CodeAt.sub codeAt_routines 192 7 (by rw [routineWords_length]; decide)
  rw [show (routineWords.drop 192).take 7 = RankBoot.Tail.patchA by decide +kernel] at link
  exact link

private theorem patchB_at : CodeAt verifyImage 0x1474 RankBoot.Tail.patchB := by
  have link := CodeAt.sub codeAt_routines 223 2 (by rw [routineWords_length]; decide)
  rw [show (routineWords.drop 223).take 2 = RankBoot.Tail.patchB by decide +kernel] at link
  exact link

/-- Yukon VC2 (ours; the patched-constant approach follows RKursatV, submission b9562a43): the unpacker's head sits in the entry block's skipped register
moves (entry words 40..45). -/
private theorem headH_at : CodeAt verifyImage 0x10a0 RankBoot.Tail.headH := by
  have link := CodeAt.sub codeAt_entryWords 40 6 (by decide)
  rw [show (entryWords.drop 40).take 6 = RankBoot.Tail.headH by decide +kernel] at link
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
61aa268a), proved in `FoldGen`.  The glue at 0x1960 and 0x20d4 sets the generator's constants and calls it twice: the
odd table (43 cells a row, modulus 7) at 0xff3c90 and the even table (54 cells, modulus 6) right after it, from the
18 descriptor halfwords at the start of the disk (0xfffd20, read through `sp`). -/

shrincs_block vgABlock := symRun {} Vdp.glueACode 0x1960#64 4
shrincs_block vgB1Block := symRun {} (Vdp.glueBCode.take 3) 0x20d4#64 3
shrincs_block vgB2Block := symRun {} ((Vdp.glueBCode.drop 4).take 2) 0x20e4#64 2

theorem vf_desc_odd : ∀ i < 9,
    (extractHalfword (bytesToWordLE ((VTape.descDisk.drop (8 * (i / 4))).take 8)) (i % 4)).toNat =
      FoldGen.descOdd.getD i 0 := by
  decide +kernel

theorem vf_desc_even : ∀ i < 9,
    (extractHalfword (bytesToWordLE ((VTape.descDisk.drop (8 * ((9 + i) / 4))).take 8)) ((9 + i) % 4)).toNat =
      FoldGen.descEven.getD i 0 := by
  decide +kernel

theorem vf_fold_bytes : FoldStream.dst = paddedFoldTable (Fold91.row91 1) ++ paddedFoldTable (Fold91.row91 0) := by
  decide +kernel

private theorem vgJump {im : Image} {s : MachineState} {p : Word} {d : BitVec 21}
    (hf : fetch im s = some (.base (.JAL .x0 d))) (hp : s.pc + signExtend21 d = p) :
    Steps im s 1 1 (s.setPC p) := by
  have hs : ordinaryStep s (.base (.JAL .x0 d)) = some (s.setPC p) := by
    simp [ordinaryStep, memoryArgumentsValid, memAccess, execInstrBr, MachineState.setReg, hp]
  exact Steps.step hf hs (Steps.refl _)

set_option maxRecDepth 40000 in
theorem vf_fold_run {im : Image} (hga : CodeAt im 0x1960#64 Vdp.glueACode) (hgb : CodeAt im 0x20d4#64 Vdp.glueBCode)
    (hT : CodeAt im 0x2de4#64 FoldGen.tabCode)
    (s : MachineState) (hpc : s.pc = 0x1960#64) (hx2 : s.getReg .x2 = W 0xfffd20)
    (hD : DataAt VTape.descDisk 0xfffd20 s)
    (hz : ∀ k : Word, 0xff3c90 ≤ k.toNat → k.toNat < 0xff4a40 → s.getMem k = 0#64) :
    ∃ t, Steps im s 12170 17300 t ∧ t.pc = 0x1c70#64 ∧
      DataAt (paddedFoldTable (Fold91.row91 1) ++ paddedFoldTable (Fold91.row91 0)) 0xff3c90 t ∧
      (∀ k : Word, (k.toNat < 0xff3c90 ∨ 0xff4a40 ≤ k.toNat) → t.getMem k = s.getMem k) := by
  have hmem : MEMORY_BYTES = 2 ^ 24 := rfl
  have hlen : VTape.descDisk.length = 40 := VTape.descDisk_length
  have lenO : (FoldGen.tabCells 7 43 FoldGen.descOdd).length = 388 := by
    rw [FoldGen.tabCells_length _ _ _ (by decide)]; rfl
  have lenE : (FoldGen.tabCells 6 54 FoldGen.descEven).length = 487 := by
    rw [FoldGen.tabCells_length _ _ _ (by decide)]; rfl
  have stA := symRun_sound vgABlock hga s hpc (by simp only [vgABlock.res, Result.obligs, Oblig.all])
  let ua := vgABlock.res.toState s
  have hua_pc : ua.pc = 0x20d4#64 := rfl
  have hua_mem : ∀ a, ua.getMem a = s.getMem a := SymState.memEq_of_nil (st := vgABlock.res.st) rfl s _
  have hua_2 : ua.getReg .x2 = W 0xfffd20 := hx2
  have hc1 : CodeAt im 0x20d4#64 (Vdp.glueBCode.take 3) := CodeAt.sub hgb 0 3 (by decide)
  have st1 := symRun_sound vgB1Block hc1 ua hua_pc (by simp only [vgB1Block.res, Result.obligs, Oblig.all])
  let u1 := vgB1Block.res.toState ua
  have hu1_pc : u1.pc = 0x20e0#64 := rfl
  have hu1_mem : ∀ a, u1.getMem a = s.getMem a := fun a =>
    (SymState.memEq_of_nil (st := vgB1Block.res.st) rfl ua _ a).trans (hua_mem a)
  have hu1_2 : u1.getReg .x2 = W 0xfffd20 := hua_2
  have hua_10 : ua.getReg .x10 = W 0xff4000 := rfl
  have hu1_10 : u1.getReg .x10 = W 0xff3c90 := by
    simp only [u1, Result.toState, SymState.toState_getReg, vgB1Block.res, RegFile.get, E.eval, BinOp.eval]
    rw [hua_10]; rfl
  have hu1_12 : u1.getReg .x12 = W 42 := rfl
  have hu1_13 : u1.getReg .x13 = W 7 := rfl
  have hu1_30 : u1.getReg .x30 = W 32768 := rfl
  have hu1_31 : u1.getReg .x31 = W 72 := rfl
  have hf1 : fetch im u1 = some (.base (.JAL .x1 3332#21)) := by
    rw [CodeAt.fetch_at hgb 3 0x505000ef#32 rfl u1 (by rw [hu1_pc]; rfl)]; rfl
  have hj1 := FoldGen.BootNtt.Steps.of_jal_reg hf1
  let u2 := (u1.setReg .x1 (u1.pc + 4#64)).setPC (u1.pc + signExtend21 3332#21)
  have hu2_pc : u2.pc = 0x2de4#64 := by show u1.pc + signExtend21 3332#21 = _; rw [hu1_pc]; rfl
  have hu2_reg : ∀ x, x ≠ .x1 → u2.getReg x = u1.getReg x := fun x hx => by
    simp only [u2, MachineState.getReg_setPC]; exact MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hx)
  have hu2_ra : u2.getReg .x1 = 0x20e4#64 := by
    simp only [u2, MachineState.getReg_setPC]; rw [MachineState.getReg_setReg_eq (by decide), hu1_pc]; rfl
  have hu2_mem : ∀ a, u2.getMem a = s.getMem a := fun a => hu1_mem a
  have hdescO : ∀ i < 9, (u2.getHalfword (W (0xfffd20 + 2 * i))).toNat = FoldGen.descOdd.getD i 0 := by
    intro i hi
    have e0 : u2.getHalfword (W (0xfffd20 + 2 * i)) = s.getHalfword (W (0xfffd20 + 2 * i)) := by
      unfold MachineState.getHalfword; rw [hu2_mem]
    rw [e0, FoldGen.half_of_dataAt hD (by decide) (by rw [hlen]; decide) i (by rw [hlen]; omega), vf_desc_odd i hi]
  obtain ⟨u3, hr3, hu3_pc, hw3, hu3_10, hu3_2, hu3_pres⟩ :=
    FoldGen.tab_run hT (m := 7) (w := 43) (base := 0xff3c90) (dp := 0xfffd20) (ds := FoldGen.descOdd) (by decide)
      (by decide) (by decide) rfl (by decide) (by decide) (by decide) (by decide) (by decide) u2 hu2_pc
      ((hu2_reg .x2 (by decide)).trans hu1_2) ((hu2_reg .x10 (by decide)).trans hu1_10)
      ((hu2_reg .x12 (by decide)).trans hu1_12) ((hu2_reg .x13 (by decide)).trans hu1_13)
      ((hu2_reg .x30 (by decide)).trans hu1_30) ((hu2_reg .x31 (by decide)).trans hu1_31) hdescO
  have hu3_pc' : u3.pc = 0x20e4#64 := by rw [hu3_pc, hu2_ra]; rfl
  have hc2 : CodeAt im 0x20e4#64 ((Vdp.glueBCode.drop 4).take 2) := CodeAt.sub hgb 4 2 (by decide)
  have st2 := symRun_sound vgB2Block hc2 u3 hu3_pc' (by simp only [vgB2Block.res, Result.obligs, Oblig.all])
  let u4 := vgB2Block.res.toState u3
  have hu4_pc : u4.pc = 0x20ec#64 := rfl
  have hu4_mem : ∀ a, u4.getMem a = u3.getMem a := SymState.memEq_of_nil (st := vgB2Block.res.st) rfl u3 _
  have hu4_2 : u4.getReg .x2 = W 0xfffd32 := hu3_2
  have hu4_10 : u4.getReg .x10 = W 0xff42a0 := hu3_10
  have hu4_12 : u4.getReg .x12 = W 53 := rfl
  have hu4_13 : u4.getReg .x13 = W 6 := rfl
  have hu4_30 : u4.getReg .x30 = W 32768 :=
    (hu3_pres .x30 (by decide)).trans ((hu2_reg .x30 (by decide)).trans hu1_30)
  have hu4_31 : u4.getReg .x31 = W 72 :=
    (hu3_pres .x31 (by decide)).trans ((hu2_reg .x31 (by decide)).trans hu1_31)
  have hf2 : fetch im u4 = some (.base (.JAL .x1 3320#21)) := by
    rw [CodeAt.fetch_at hgb 6 0x4f9000ef#32 rfl u4 (by rw [hu4_pc]; rfl)]; rfl
  have hj2 := FoldGen.BootNtt.Steps.of_jal_reg hf2
  let u5 := (u4.setReg .x1 (u4.pc + 4#64)).setPC (u4.pc + signExtend21 3320#21)
  have hu5_pc : u5.pc = 0x2de4#64 := by show u4.pc + signExtend21 3320#21 = _; rw [hu4_pc]; rfl
  have hu5_reg : ∀ x, x ≠ .x1 → u5.getReg x = u4.getReg x := fun x hx => by
    simp only [u5, MachineState.getReg_setPC]; exact MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hx)
  have hu5_ra : u5.getReg .x1 = 0x20f0#64 := by
    simp only [u5, MachineState.getReg_setPC]; rw [MachineState.getReg_setReg_eq (by decide), hu4_pc]; rfl
  have hu5_mem : ∀ a, u5.getMem a = u3.getMem a := fun a => hu4_mem a
  have hdescE : ∀ i < 9, (u5.getHalfword (W (0xfffd32 + 2 * i))).toNat = FoldGen.descEven.getD i 0 := by
    intro i hi
    have e0 : u5.getHalfword (W (0xfffd32 + 2 * i)) = s.getHalfword (W (0xfffd20 + 2 * (9 + i))) := by
      rw [show 0xfffd32 + 2 * i = 0xfffd20 + 2 * (9 + i) by omega]
      have e1 : u5.getHalfword (W (0xfffd20 + 2 * (9 + i))) = u3.getHalfword (W (0xfffd20 + 2 * (9 + i))) := by
        unfold MachineState.getHalfword; rw [hu5_mem]
      rw [e1, hw3.half (by omega) (by omega) (Or.inr (by rw [lenO] <;> omega))]
      unfold MachineState.getHalfword; rw [hu2_mem]
    rw [e0, FoldGen.half_of_dataAt hD (by decide) (by rw [hlen]; decide) (9 + i) (by rw [hlen]; omega),
      vf_desc_even i hi]
  obtain ⟨u6, hr6, hu6_pc, hw6, -, -, -⟩ :=
    FoldGen.tab_run hT (m := 6) (w := 54) (base := 0xff42a0) (dp := 0xfffd32) (ds := FoldGen.descEven) (by decide)
      (by decide) (by decide) rfl (by decide) (by decide) (by decide) (by decide) (by decide) u5 hu5_pc
      ((hu5_reg .x2 (by decide)).trans hu4_2) ((hu5_reg .x10 (by decide)).trans hu4_10)
      ((hu5_reg .x12 (by decide)).trans hu4_12) ((hu5_reg .x13 (by decide)).trans hu4_13)
      ((hu5_reg .x30 (by decide)).trans hu4_30) ((hu5_reg .x31 (by decide)).trans hu4_31) hdescE
  have hu6_pc' : u6.pc = 0x20f0#64 := by rw [hu6_pc, hu5_ra]; rfl
  have hf3 : fetch im u6 = some (.base (.JAL .x0 2096000#21)) := by
    rw [CodeAt.fetch_at hgb 7 0xb81ff06f#32 rfl u6 (by rw [hu6_pc']; rfl)]; rfl
  have hj3 : Steps im u6 1 1 (u6.setPC 0x1c70#64) := vgJump hf3 (by rw [hu6_pc']; rfl)
  have hm6 : ∀ k, (u6.setPC 0x1c70#64).getMem k = u6.getMem k := fun _ => MachineState.getMem_setPC
  have cellsO : ∀ g < (FoldGen.tabCells 7 43 FoldGen.descOdd).length,
      FoldGen.w32 (u6.setPC 0x1c70#64) (0xff3c90 + 4 * g) = (FoldGen.tabCells 7 43 FoldGen.descOdd).getD g 0 := by
    intro g hg
    rw [lenO] at hg
    rw [FoldGen.w32_congr hm6, hw6.out (0xff3c90 + 4 * g) (by omega) (by omega) (Or.inl (by omega)),
      FoldGen.w32_congr hu5_mem, hw3.cells g (by rw [lenO]; exact hg)]
  have cellsE : ∀ g < (FoldGen.tabCells 6 54 FoldGen.descEven ++ [0]).length,
      FoldGen.w32 (u6.setPC 0x1c70#64) (0xff42a0 + 4 * g) = (FoldGen.tabCells 6 54 FoldGen.descEven ++ [0]).getD g 0 := by
    intro g hg
    rw [List.length_append, lenE] at hg
    rw [FoldGen.w32_congr hm6, List.getD_eq_getElem?_getD]
    by_cases hg' : g < 487
    · rw [List.getElem?_append_left (by rw [lenE]; exact hg'), ← List.getD_eq_getElem?_getD]
      exact hw6.cells g (by rw [lenE]; exact hg')
    · have h7 : g = 487 := by simp at hg; omega
      subst h7
      rw [List.getElem?_append_right (by rw [lenE] <;> omega), lenE]
      simp only [Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
      rw [hw6.out (0xff42a0 + 4 * 487) (by omega) (by omega) (Or.inr (by rw [lenE] <;> omega)),
        FoldGen.w32_congr hu5_mem,
        hw3.out (0xff42a0 + 4 * 487) (by omega) (by omega) (Or.inr (by rw [lenO] <;> omega)),
        FoldGen.w32_congr hu2_mem, FoldGen.w32_def s (by omega) (by omega),
        hz (W (0xff42a0 + 4 * 487 - (0xff42a0 + 4 * 487) % 8)) (by decide) (by decide)]
      all_goals rfl
  have dO : DataAt (paddedFoldTable (Fold91.row91 1)) 0xff3c90 (u6.setPC 0x1c70#64) := by
    rw [← FoldGen.tabWords_odd1]
    exact FoldGen.dataAt_of_cells cellsO (by decide) (by rw [lenO]; decide)
  have dE : DataAt (paddedFoldTable (Fold91.row91 0)) 0xff42a0 (u6.setPC 0x1c70#64) := by
    rw [← FoldGen.tabWords_even]
    exact FoldGen.dataAt_of_cells cellsE (by decide) (by rw [List.length_append, lenE]; decide)
  have lpO : (paddedFoldTable (Fold91.row91 1)).length = 1552 := by
    rw [← FoldGen.tabWords_odd1, FoldGen.wordsLE_length', FoldGen.pairWords_length, lenO] <;> rfl
  refine ⟨u6.setPC 0x1c70#64, Steps.of_eq (((((((stA.trans st1).trans hj1).trans hr3).trans st2).trans hj2).trans hr6).trans hj3)
    (by decide) (by decide), rfl, NttBoot.joinData dO dE (by rw [lpO]) (by rw [lpO]), ?_⟩
  intro k hk
  rw [hm6, hw6.keys k (by rw [lenE]; omega), hu5_mem, hw3.keys k (by rw [lenO]; omega), hu2_mem]

theorem verify_start_init (msg : Message) (pk : PublicKey) (sig : Bytes 2754) :
    let s := initialState vfSub .verify (msg, pk, sig)
    ∃ t, Steps verifyImage s 107147 112277 t ∧ t.pc = VF_PC_unpack_sig ∧
      t.getReg .x1 = 0x1004#64 ∧ t.getReg .x2 = BitVec.ofNat 64 STACK_TOP ∧
      PkInMem t pk ∧ MsgInMem t msg ∧ readBuffer t 80 2754 = sig ∧ RodataAt t ∧
      ∀ a : Word, 2834 ≤ a.toNat → a.toNat < 0xfe05f0 → t.getMem a = 0 := by
  intro s
  obtain ⟨hpc, hr, hpk, hmsg, hsig, hro, hzero⟩ := verify_init msg pk sig
  let u := surviveEntry.res.toState s
  have he := symRun_sound surviveEntry codeAt_entry s hpc
    (by simp [Result.obligs, surviveEntry.res, Oblig.all])
  have blank : Vdp.Blank u := by
    intro a ha hb
    change s.getMem (W a) = _
    apply hzero
    · rw [W,bv_ofNat_toNat_of_lt (by omega)];omega
    · rw [W,bv_ofNat_toNat_of_lt (by omega)];unfold diskBase;omega
  have packet : DataAt (VTape.descDisk ++ RankBoot.vsgCompact) 0xfffd20 u := by
    intro i hi
    exact hro i hi
  obtain ⟨desc,ranks⟩ := DpBoot.split_data (b := 0xfffd48) packet
    (by rw [VTape.descDisk_length]) (by rw [VTape.descDisk_length])
  have zf : ∀ k : Word, 0xff3c90 ≤ k.toNat → k.toNat < 0xff4a40 → u.getMem k = 0#64 := by
    intro k l h
    change s.getMem k = _
    exact hzero k (by omega) (by unfold diskBase; omega)
  obtain ⟨w,uw,wp,load,wf⟩ := vf_fold_run glueA_at glueB_at tab_at u rfl hr desc zf
  have fresh : Vdp.Blank w := fun q hq hlt =>
    (wf (W q) (.inl (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega))).trans (blank q hq hlt)
  have packed : DataAt RankBoot.vsgCompact 0xfffd48 w := by
    apply Vdp.keep_data ranks _ (by rw [RankBoot.vsgCompact_len]; decide)
    intro x lo _
    exact wf x (.inr (by omega))
  have load' : DataAt FoldStream.dst 0xff3c90 w := by rw [vf_fold_bytes]; exact load
  obtain ⟨t,ht,hentry,hra,hsp,data,frame⟩ :=
    Vdp.restore (Vdp.schedule vdp_at glueA_at glueB_at handoff_at prepA_at prepB_at headH_at patchA_at patchB_at mid_at fin_at early_at late_at hj_at)
      (s := w) wp fresh load' packed
  have hs : MemEqOutside [(0xfe05f0,0x1000000)] s t := by
    intro a ha
    have before : t.getMem a = w.getMem a := frame a ha
    simp at ha
    exact before.trans (wf a (by omega))
  have eq (a : Word) (h : a.toNat < 0xfe05f0) : t.getMem a = s.getMem a :=
    hs a (by simp [h])
  refine ⟨t,(he.trans uw).trans ht,hentry,hra,hsp,
    ⟨(eq _ (by decide)).trans hpk.1,(eq _ (by decide)).trans hpk.2⟩,?_,?_,?_,?_⟩
  · intro i hi
    have l : (BitVec.ofNat 64 (48+8*i)).toNat < 0xfe05f0 := by
      rw [bv_ofNat_toNat_of_lt (by omega)]
      omega
    exact (eq _ l).trans (hmsg i hi)
  · exact (vdp_keep_sig hs (by simp) (by simp)).trans hsig
  · unfold RodataAt
    rw [DpBoot.original]
    exact data
  · intro a lo hi
    exact (eq a hi).trans (hzero a lo (by unfold diskBase;omega))

end Survive
end ShrincsGolfCandidate.S2769.Machine
