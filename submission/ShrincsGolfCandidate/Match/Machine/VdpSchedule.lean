-- Modified 2026-12-22 (Yukon, HTV relink; ours)
-- Modified 2026-12-22 (Yukon, B44: relinked; ours)
-- Modified 2026-12-21 (v234, row2: fuse paired rows with packed stores, encode the schedule, reuse rank cursors and delay the mask, following #7b (idea: RKursatV, submission 0ba8e4cd) and EV (idea: ty-perbole, submission e4c66d28)): verify 8,941 -> 8,841 B, VF_OWN 256,911 -> 249,373, total 33,505.
-- Modified 2026-12-21 (Yukon, Rodec: 81 rank words at image end; idea: yukonautominer, submission ec8429a8)
-- Modified 2026-12-21 (Yukon, P3v: verifier peepholes, SmMerge sharing, and modular residue/carry-add helper sharing; ours)
-- Modified 2026-12-20 (Yukon, EV: the verifier's fold-table generator drops its final zero store and pointer step, the pointer step moving into the packed-key routine's spare word before the second call; idea: ty-perbole, submission e4c66d28): verify 9,032 -> 9,024 B, VF_OWN -3
-- Modified 2026-12-19 (Yukon, C16: the suffix decoder's unrolled digit scripts become a 64-byte op table read by a 17-word interpreter, with an 8-word entry stub copying the table to 0xfc0; idea: RKursatV, submission 979dcf0d (change 16)): verify 9,312 -> 9,032 B, VF_OWN +355
-- Modified 2026-12-19 (Yukon, C15: one field loop serves the unpacker's 133 chain fields, top quotient and four carried quotients, and the code behind it moves down 61 words; idea: RKursatV, submission 979dcf0d (change 15)): verify 9,556 -> 9,312 B, VF_OWN +78
-- Modified 2026-12-19 (Yukon, TL: the verifier fold's ten unrolled tree-word stores become a 3-word loop and the fold tail and boot code shift up 7 words; idea: RKursatV, submission 0ba8e4cd): verify 9,584 -> 9,556 B, VF_OWN +80
-- Modified 2026-12-19 (Yukon, RL: verifier relink, 14 nop words dropped and every jump across them re-encoded; ours): verify 9,640 -> 9,584 B, VF_OWN -18
-- Modified 2026-12-19 (Yukon, CL-b: the fold's 26 freed words are cashed, the code behind them moves up 0x68 bytes; idea: RKursatV, submission 0ba8e4cd): fold-tail and boot addresses -0x68, moved jumps re-encoded
-- Modified 2026-12-19 (Yukon, #7b: the row routine falls into the quad loop and the plain copy loop; the bulk copy and the `jal x3`/`jalr x3` pair go; idea: RKursatV, submission 0ba8e4cd): boot words behind the runtime block move up 2 words; jumps re-encoded; `synthCode` loses the bulk copy; pass totals +4,542 / +1,800 / +6,102
-- Modified 2026-12-19 (Yukon, F10h: the tail unpacker's last 17 words fill the verifier fold's two dead holes; idea: RKursatV, submission 0ba8e4cd): `synthCode` 209 words; `Schedule.early`/`late`
-- Modified 2026-12-19 (Yukon, F10 cash: the fold-table generator moves into the fold's free words at 0x2cf0; idea: RKursatV, submission 0ba8e4cd)
-- Modified 2026-12-19 (Yukon, #8 cash 2: the tail unpacker's last block and the handoff jump move into the packed root's free words at 0x21e0 behind `j 0x21e0`; idea: RKursatV, submission 0ba8e4cd): `handoffJCode` at 0x21fc, `synthCode` 226 words, `Schedule.fin`
-- Modified 2026-12-19 (Yukon, #8 cash: the tail unpacker's 12-word spread/fill block moves into the merge routine's free words at 0x1fc4 and the boot block behind it moves up 12 words; idea: RKursatV, submission 0ba8e4cd): `handoffJCode` at 0x3394, `synthCode` 233 words, `Schedule.mid`
-- Modified 2026-12-18 (Yukon, V-t: the verifier's fold tables from 36 descriptor bytes (idea: kasimir47, submission 6439128f; RKursatV's table generator, PR 998, submission 61aa268a)): prepare sets x9 = 0xff4a40 and falls through to 0x2e3c (no fold stream); `glueACode`, `glueBCode` (new) replace the fold stream body in `Schedule`.
-- Modified 2026-12-18 (Yukon, V-r: the quad loop stops at the first zero fourth sum; idea: sharpbound, PR 1010, submission aae8d763-6749-40e8-bedc-5e2662638915, implemented from its note only): the table groups take 22,345, 7,297 and 26,965 steps.
-- Modified 2026-12-18 (Yukon, VC2: unpacker head in the entry block's skipped moves; the patched-constant approach follows RKursatV, submission b9562a43): the rank install is 144 words (its head sits in the entry block at 0x10a0); synthCode 245 words; the handoff jump and the bulk copy moved down 4 words.
-- Modified 2026-12-18 (Yukon, VC: tail-unpacker words in never-executed routine words; the patched-constant approach follows RKursatV, submission b9562a43): the rank install is 148 words (its patch block sits at 0x13f8/0x1474); synthCode 249 words; the handoff jump and the bulk copy moved down 6 words.
-- Modified 2026-12-18 (Yukon, V14: start-up prepare words in ht_verify's dead words; RKursatV, submission b9562a43): the prepare block is three pieces (0x1c70, 0x1d04 in ht_verify's dead words, 0x2e30); synthCode 255 words; the table schedule, rank install, handoff jump and bulk copy moved down 6 words; their calls re-encoded.
-- Modified 2026-12-18 (Yukon, V13: boot handoff and tape set-up in bgs_verify's dead words; RKursatV, submission b9562a43): the handoff sits at 0x18d0 (bgs_verify's dead words) behind `j 0x18d0` at 0x3404; synthCode 261 words; bulk copy 0x3408.
-- Modified 2026-12-18 (Yukon, V12: start-up fold body in the packed-key routine's dead words; RKursatV, submission b9562a43): the fold-stream body and exit are taken at 0x20d4/0x20f4 (the packed-key routine's dead words); synthCode 264 words; the fold call is `jal ra,0x20d4`, its exit `j 0x2e54`.
-- Modified 2026-12-18 (Yukon, Q6 = P6 = Y6 on PR 1018: verifier info rows as a byte stream): verifier pcs behind the tail unpacker moved up 8 bytes; the rank install `RankBoot.vsgCode` is 154 words; handoff, fold body and its exit follow at 0x3404/0x3414/0x3434 (jumps re-encoded); 273 boot words; the verifier stores the 72 info rows as header nibbles and big-endian bytes (cut C5): disk 960 bytes at 0xfffc40, verifier 10,528 bytes.
-- Modified 2026-12-18 (Yukon, Q3 = P3 = Y3 on PR 1018: verifier rounds generator): verifier pcs behind the tail unpacker moved up 40 bytes; the rank install `RankBoot.vsgCode` is 152 words; handoff, fold body and its exit follow at 0x33fc/0x340c/0x342c (jumps re-encoded); 271 boot words; the verifier stores round rows 0, 1, 2 and 14 and generates rows 3..13 at start-up (cut C3): disk 1,440 bytes at 0xfffa60, verifier 10,912 bytes.
-- Modified 2026-12-18 (Yukon, Q2 = P2 = Y2 on PR 1018: verifier info rows copy): verifier pcs behind the tail unpacker moved up 64 bytes; the rank install `RankBoot.vsgCode` is 142 words; handoff, fold body and its exit follow at 0x33d4/0x33e4/0x3404 (jumps re-encoded); 261 boot words; the verifier stores info rows 0..31 and 48..71 and copies rows 32..47 from rows 0..15 at start-up (cut C4): disk 1,520 bytes at 0xfffa10, verifier 10,952 bytes.
-- Modified 2026-12-18 (Yukon, Q1 = P1 = Y1 on PR 1018: verifier divisor fill): verifier pcs behind the tail unpacker moved up 36 bytes (dictionary loop 40); the rank install is the verifier's `RankBoot.vsgCode` (126 words); handoff, fold body and its exit follow at 0x3394/0x33a4/0x33c4 (jumps re-encoded); 245 boot words; the verifier stores divisors 0..9, 41, 42 and fills the 32 equal cells 9..40 at start-up (cut C2): disk 1,648 bytes at 0xfff990, verifier 11,016 bytes.
-- Modified 2026-12-17 (Yukon, PR 996 rank generator in the PR 1006 verifier): the rank install at 0x2ef4 is `RankBoot.sgCode` (PR 996's 85-word generator and the 32-word tail unpacker, 117 words for 61), as in our level m; the handoff, fold body, its exit and the bulk copy move up by 56 words (0x3370, 0x3380, 0x33a0, 0x33a4) and the jumps into and out of them follow; the boot region is 236 words; the row groups cost 110 fewer cycles per call.
-- Modified 2026-12-17 by ty-perbole. Relink verifier helpers, fold and startup after sharing path routes.
-- Modified 2026-12-16 by ty-perbole. Count plain and table pairs, join parity paths.
-- Modified 2026-12-16 by ty-perbole. Adapt Sikloon-btc PR 994 (9a7f6b94) path schedules to a shorter fold and packed startup.
-- Modified 2026-12-16. Count the mask loop and share the pair-output routines.
-- Modified 2026-12-16. Share the indexed verifier-chain loads and setup, then relocate startup.
-- Modified 2026-12-16. Rebase prasincs PR 992 boot loops on PiHiker PR 993 key generation and short verifier.
-- Modified 2026-12-16. Rebase prasincs PR 992 P3/P4 verifier loops onto Sikloon-btc PR 991 and adjust handoff, cycle counts and size.
-- Modified 2026-12-16 (Yukon, digit calls): the verifier code behind the suffix groups moved down by 122 words; addresses and jump words follow.
-- Modified 2026-12-16 (Yukon, scan loop): the verifier code behind the long-division scan moved down by 210 words; addresses and jump words follow.
-- Modified 2026-12-16 (Yukon, limb loop): the verifier code behind the suffix limb copy moved down by 250 words; addresses and jump words follow.
-- Modified 2026-12-16 (Yukon, group loop): the verifier code behind the suffix groups moved down by 580 words; addresses and jump words follow.
-- Modified 2026-12-16 (Yukon, link P4): constant-step loop for the width-43 row table; base Yukon link P3 on PiHiker PR 984 (3a035605), itself from matejbester PR 974.
-- Modified 2026-12-16 (Yukon, link P3): verifier row-call block as counted loops; base Yukon link P2 on PiHiker PR 984 (3a035605), itself from matejbester PR 974.
-- Modified 2026-12-16 by PiHiker. Store the rank runs as keys to a two-byte dictionary.
-- Modified 2026-12-16 by PiHiker. Batch row copies in groups of four.
-- Modified 2026-12-16 by PiHiker. Decode the shared fold dictionary in memory.
-- Modified 2026-12-16 by PiHiker. Decode the shared fold dictionary in memory.
-- Modified 2026-12-16 by PiHiker. Verifier packing after Sikloon-btc PR 980 (f26e9c78aa8), on hashsmasher420 PR 979. Repack the reflected decoder and three helpers.
-- Modified 2026-12-16 by PiHiker. Share the verifier's two WOTS loop bodies with an x1 return link.
import ShrincsGolfCandidate.Match.Machine.RankInstall
import ShrincsGolfCandidate.Match.Machine.RankCwInstall
-- Modified 2026-12-16 by PiHiker. Concrete short verifier schedule.
import ShrincsGolfCandidate.Match.Machine.VdpCalls
import ShrincsGolfCandidate.Match.Machine.FoldStream

namespace ShrincsGolfCandidate.S2769.Machine.Vdp

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open NttBoot Survive WDp
open DpBoot (saved ScanRegs Apart read_away Pad CellRow scratch window runVal pad_write
  segment emit_segment spanBounds segment_length last)

set_option maxRecDepth 8000
set_option maxHeartbeats 1800000


/-- Yukon V14 (RKursatV, submission b9562a43): the first six prepare words sit in `ht_verify`'s dead words at 0x1bb8 and
0x1c4c, chained by jumps; 0x2b18 holds the marker store before the row seeds. -/
def prepACode : List (BitVec 32) := [0x00010413#32, 0x00ff54b7#32, 0xa4048493#32, 0x0880006f#32]
shrincs_block prepABlock := symRun {} prepACode 0x1b98#64 4
def prepBCode : List (BitVec 32) := [0x00fe15b7#32, 0x80058593#32, 0x00100393#32, 0x6a90006f#32]
shrincs_block prepBBlock := symRun {} prepBCode 0x1c2c#64 4
def prepareCode : List (BitVec 32) := [0x0075b023#32]

/-- Yukon V-t: the generator glue.  At 0x18e0 (`bgs_verify`'s dead words): x30 = 32768, x31 = 72, x10 = 0xff4000
and the jump to 0x1fd0 (the packed-key routine's dead words): x10 = 0xff3c90, the odd table (modulus 7, 43 cells),
x10 += 4 past the odd table's pad cell (Yukon EV), the even table (modulus 6, 54 cells), both by `jal ra,0x2a7c`, then the jump to the prepare words at 0x1bb8. -/
def glueACode : List (BitVec 32) := [0x00008f37#32, 0x04800f93#32, 0x00ff4537#32, 0x6d40006f#32]
def glueBCode : List (BitVec 32) := [0xc9050513#32, 0x02a00613#32, 0x00700693#32, 0x299000ef#32, 0x00450513#32,
  0x03500613#32, 0x00600693#32, 0x289000ef#32, 0xbd9ff06f#32]
shrincs_block prepareBlock := symRun {} prepareCode 0x2ae0#64 3

def commonSeed : List (BitVec 32) := [0x0074b023#32, 0x00848493#32, 0x01610b13#32]
shrincs_block seedBlock := symRun {} commonSeed 0x2b08#64 3

def seedACode : List (BitVec 32) := [0x024000ef#32]
shrincs_block seedABlock := symRun {} seedACode 0x2ae4#64 4

def resumeBCode : List (BitVec 32) := [0x00fea5b7#32, 0x80058593#32, 0x00410b13#32, 0x020000ef#32]
shrincs_block resumeBBlock := symRun {} resumeBCode 0x2ae8#64 4

def seedCCode : List (BitVec 32) := [0x00fe15b7#32, 0x80058593#32, 0x008000ef#32]
shrincs_block seedCBlock := symRun {} seedCCode 0x2af8#64 6

def toRankCode : List (BitVec 32) := [0x09c0006f#32]
shrincs_block toRankBlock := symRun {} toRankCode 0x2b04#64 1

private theorem size_sub (w p lo n : Nat) :
    (chunks w p lo n).length = 8*dpStart w p (lo+n+1) - 8*dpStart w p (lo+1) := by
  have h := chunks_size w p lo n
  omega

theorem plain_length : (chunks 43 11 0 11).length = 12512 := by
  rw [size_sub]
  rfl

theorem tailB_length : (chunks 43 9 9 2).length = 4872 := by
  rw [size_sub]
  rfl

theorem broad_length : (chunks 54 10 0 11).length = 16696 := by
  rw [size_sub]
  rfl

/-- At 0x185c, in `bgs_verify`'s dead words (Yukon V13; RKursatV, submission b9562a43). -/
def handoffCode : List (BitVec 32) := [
  0x000010b7#32, 0x00408093#32, 0x00fa0137#32, 0x0810006f#32]
shrincs_block handoffBlock := symRun {} handoffCode 0x183c#64 5

def handoffJCode : List (BitVec 32) := [0xf78ff06f#32]
shrincs_block handoffJBlock := symRun {} handoffJCode 0x20c4#64 1

def foldExit : List (BitVec 32) := [0x7e10006f#32]
shrincs_block foldExitBlock := symRun {} foldExit 0x1fc0#64 2


def synthCode := prepareCode ++ seedACode ++ resumeBCode ++ seedCCode ++ toRankCode ++ commonSeed ++
  preCode ++ Row2.loop ++ testCode ++ returnCode ++ RankBoot.vsgCode

theorem synth_length : synthCode.length = 122 := by rfl

structure Schedule (im : Image) : Prop where
  engine : Engine im
  prepA : CodeAt im 0x1b98 prepACode
  prepB : CodeAt im 0x1c2c prepBCode
  prepare : CodeAt im 0x2ae0 prepareCode
  seedA : CodeAt im 0x2ae4 seedACode
  resumeB : CodeAt im 0x2ae8 resumeBCode
  seedC : CodeAt im 0x2af8 seedCCode
  seed : CodeAt im 0x2b08 commonSeed
  toRank : CodeAt im 0x2b04 toRankCode
  ranks : CodeAt im 0x2ba0 RankBoot.vsgCode
  mid : CodeAt im 0x1e94 RankBoot.Tail.vmidCode
  fin : CodeAt im 0x20a8 RankBoot.Tail.vendCode
  early : CodeAt im 0x2838 RankBoot.Tail.vearlyCode
  late : CodeAt im 0x2aa8 RankBoot.Tail.vlateCode
  handoffJ : CodeAt im 0x20c4 handoffJCode
  headH : CodeAt im 0x1078 RankBoot.Tail.headH
  patchA : CodeAt im 0x13a0 RankBoot.Tail.patchA
  patchB : CodeAt im 0x1410 RankBoot.Tail.patchB
  handoff : CodeAt im 0x183c handoffCode
  glueA : CodeAt im 0x18c0 glueACode
  glueB : CodeAt im 0x1fa0 glueBCode

theorem schedule {im : Image} (hc : CodeAt im 0x2ae0 synthCode)
    (hga : CodeAt im 0x18c0 glueACode) (hgb : CodeAt im 0x1fa0 glueBCode) (hh : CodeAt im 0x183c handoffCode)
    (hpa : CodeAt im 0x1b98 prepACode) (hpb : CodeAt im 0x1c2c prepBCode)
    (hqh : CodeAt im 0x1078 RankBoot.Tail.headH) (hqa : CodeAt im 0x13a0 RankBoot.Tail.patchA) (hqb : CodeAt im 0x1410 RankBoot.Tail.patchB)
    (hmid : CodeAt im 0x1e94 RankBoot.Tail.vmidCode) (hfin : CodeAt im 0x20a8 RankBoot.Tail.vendCode)
    (hea : CodeAt im 0x2838 RankBoot.Tail.vearlyCode) (hla : CodeAt im 0x2aa8 RankBoot.Tail.vlateCode)
    (hhj : CodeAt im 0x20c4 handoffJCode) : Schedule im :=
  ⟨⟨CodeAt.sub hc 13 15 (by decide),CodeAt.sub hc 28 18 (by decide),
     CodeAt.sub hc 46 1 (by decide),CodeAt.sub hc 47 1 (by decide)⟩,
   hpa,hpb,CodeAt.sub hc 0 1 (by decide),CodeAt.sub hc 1 1 (by decide),
   CodeAt.sub hc 2 4 (by decide),CodeAt.sub hc 6 3 (by decide),
   CodeAt.sub hc 10 3 (by decide),CodeAt.sub hc 9 1 (by decide),CodeAt.sub hc 48 74 (by decide),
   hmid,hfin,hea,hla,hhj,hqh,hqa,hqb,hh,hga,hgb⟩

end ShrincsGolfCandidate.S2769.Machine.Vdp
