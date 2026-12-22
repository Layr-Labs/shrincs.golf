-- Modified 2026-12-22 (Yukon, P6b / V-CLEAN + V-ECALL-64 + V-RODEC: verifier rank/div56/shift/ecall-tail tightening (ours) and placed Rodec startup suffix decoder (idea: jackylee0424, submission 01563469))
-- Modified 2026-12-21 (Yukon, P3v: verifier peepholes, SmMerge sharing, and modular residue/carry-add helper sharing; ours)
-- Modified 2026-12-20 (Yukon, EV: the verifier's fold-table generator drops its final zero store and pointer step, the pointer step moving into the packed-key routine's spare word before the second call; idea: ty-perbole, submission e4c66d28): verify 9,032 -> 9,024 B, VF_OWN -3
-- Modified 2026-12-19 (Yukon, C16: the suffix decoder's unrolled digit scripts become a 64-byte op table read by a 17-word interpreter, with an 8-word entry stub copying the table to 0xfc0; idea: RKursatV, submission 979dcf0d (change 16)): verify 9,312 -> 9,032 B, VF_OWN +355
-- Modified 2026-12-19 (Yukon, C15: one field loop serves the unpacker's 133 chain fields, top quotient and four carried quotients, and the code behind it moves down 61 words; idea: RKursatV, submission 979dcf0d (change 15)): verify 9,556 -> 9,312 B, VF_OWN +78
-- Modified 2026-12-19 (Yukon, TL: the verifier fold's ten unrolled tree-word stores become a 3-word loop and the fold tail and boot code shift up 7 words; idea: RKursatV, submission 0ba8e4cd): verify 9,584 -> 9,556 B, VF_OWN +80
-- Modified 2026-12-19 (Yukon, RL: verifier relink, 14 nop words dropped and every jump across them re-encoded; ours): verify 9,640 -> 9,584 B, VF_OWN -18
-- Modified 2026-12-19 (Yukon, CL-b: the fold's 26 freed words are cashed, the code behind them moves up 0x68 bytes; idea: RKursatV, submission 0ba8e4cd): fold-tail and boot addresses -0x68, moved jumps re-encoded
-- Modified 2026-12-19 (Yukon, #7b: the row routine falls into the quad loop and the plain copy loop; the bulk copy and the `jal x3`/`jalr x3` pair go; idea: RKursatV, submission 0ba8e4cd): boot words behind the runtime block move up 2 words; jumps re-encoded; `synthCode` loses the bulk copy; pass totals +4,542 / +1,800 / +6,102
-- Modified 2026-12-19 (Yukon, F10h: the tail unpacker's last 17 words fill the verifier fold's two dead holes; idea: RKursatV, submission 0ba8e4cd): `synthCode` 209 words; `Schedule.early`/`late`
-- Modified 2026-12-19 (Yukon, F10 cash: the fold-table generator moves into the fold's free words at 0x2cf4; idea: RKursatV, submission 0ba8e4cd)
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


/-- Yukon V14 (RKursatV, submission b9562a43): the first six prepare words sit in `ht_verify`'s dead words at 0x1c24 and
0x1cb8, chained by jumps; 0x2c48 keeps the marker store, the fold argument and the fold call. -/
def prepACode : List (BitVec 32) := [0x00010413#32, 0x00ff54b7#32, 0xa4048493#32, 0x0880006f#32]
shrincs_block prepABlock := symRun {} prepACode 0x1c24#64 4
def prepBCode : List (BitVec 32) := [0x00fe15b7#32, 0x80058593#32, 0x00100393#32, 0x7850006f#32]
shrincs_block prepBBlock := symRun {} prepBCode 0x1cb8#64 4
def prepareCode : List (BitVec 32) := [0x0075b023#32]

/-- Yukon V-t: the generator glue.  At 0x1934 (`bgs_verify`'s dead words): x30 = 32768, x31 = 72, x10 = 0xff4000
and the jump to 0x2054 (the packed-key routine's dead words): x10 = 0xff3c90, the odd table (modulus 7, 43 cells),
x10 += 4 past the odd table's pad cell (Yukon EV), the even table (modulus 6, 54 cells), both by `jal ra,0x3408`, then the jump to the prepare words at 0x1c24. -/
def glueACode : List (BitVec 32) := [0x00008f37#32, 0x04800f93#32, 0x00ff4537#32, 0x7140006f#32]
def glueBCode : List (BitVec 32) := [0xc9050513#32, 0x02a00613#32, 0x00700693#32, 0x2ad000ef#32, 0x00450513#32,
  0x03500613#32, 0x00600693#32, 0x29d000ef#32, 0xbb1ff06f#32]
shrincs_block prepareBlock := symRun {} prepareCode 0x2c48#64 3

def seedACode : List (BitVec 32) := [0x00100513#32, 0xfd9ff0ef#32]
shrincs_block seedABlock := symRun {} seedACode 0x2c4c#64 3

def setACode : List (BitVec 32) := [0x01600b13#32, 0x0e800c93#32]
shrincs_block setABlock := symRun {} setACode 0x2c54#64 3

def loopACode : List (BitVec 32) := 0xea858613#32 :: 0x000b0513#32 :: 0xf49ff0ef#32 :: stepKCode

theorem loopA_head :
    decodeInstruction 0xea858613#32 = some (.base (.ADDI .x12 .x11 3752#12)) ∧
    decodeInstruction 0x000b0513#32 = some (.base (.ADDI .x10 .x22 0#12)) ∧
    decodeInstruction 0xf49ff0ef#32 = some (.base (.JAL .x1 2096968#21)) ∧
    signExtend12 3752#12 = -W (8*43) ∧ signExtend12 0#12 = 0#64 ∧
    addr 0x2c5c 2 + signExtend21 2096968#21 = 0x2bac ∧
    ((addr 0x2c5c 2 + 4#64) &&& ~~~1#64) = addr 0x2c5c 3 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem loopA_spans : ∀ i < 9, widthAt 43 11 (0+i) = 43 ∧
    dpSpan 43 11 (0+i+1) + 21 = dpSpan 43 11 (0+i+2) ∧ dpSpan 43 11 (0+i+2) ≠ 232 := by
  decide

theorem loopA_last : widthAt 43 11 (0+9) = 43 ∧ dpSpan 43 11 (0+9+1) + 21 = 232 := by
  decide

def lastACode : List (BitVec 32) := [0xea858613#32, 0x18f00513#32, 0xf35ff0ef#32]

theorem lastA_calls : ∀ i < 1, Call lastACode 0x2c70 i 43 11 (10+i) := by
  intro i hi
  rw [show i = 0 by omega]
  exact ⟨0xea858613#32, 0x18f00513#32, 0xf35ff0ef#32, 3752#12, 399#12, 2096948#21,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem size_sub (w p lo n : Nat) :
    (chunks w p lo n).length = 8*dpStart w p (lo+n+1) - 8*dpStart w p (lo+1) := by
  have h := chunks_size w p lo n
  omega

theorem plain_length : (chunks 43 11 0 11).length = 12512 := by
  rw [size_sub]
  rfl

theorem plain_cycles : 2 + (groupCost 43 11 0 (9+1) + 2*(9+1)) + groupCost 43 11 10 1 = 26887 := by
  rfl

def resumeBCode : List (BitVec 32) := [0x00fea5b7#32, 0x80058593#32]
shrincs_block resumeBBlock := symRun {} resumeBCode 0x2c7c#64 3

def tailBCode : List (BitVec 32) :=
  [0xeb058613#32, 0x0d200513#32, 0xf21ff0ef#32,
   0xeb058613#32, 0x18f00513#32, 0xf15ff0ef#32]

theorem tailB_calls : ∀ i < 2, Call tailBCode 0x2c84 i 43 9 (9+i) := by
  intro i hi
  have h : i=0 ∨ i=1 := by omega
  rcases h with rfl | rfl
  · exact ⟨0xeb058613#32, 0x0d200513#32, 0xf21ff0ef#32, 3760#12, 210#12, 2096928#21,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨0xeb058613#32, 0x18f00513#32, 0xf15ff0ef#32, 3760#12, 399#12, 2096916#21,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem tailB_length : (chunks 43 9 9 2).length = 4872 := by
  rw [size_sub]
  rfl

theorem tailB_cycles : groupCost 43 9 9 2 = 9097 := by rfl

def resumeCCode : List (BitVec 32) := [0x00fe15b7#32, 0x80058593#32]
shrincs_block resumeCBlock := symRun {} resumeCCode 0x2c9c#64 3

def seedCCode : List (BitVec 32) := [0x00100513#32, 0xf81ff0ef#32]
shrincs_block seedCBlock := symRun {} seedCCode 0x2ca4#64 3

def setCCode : List (BitVec 32) := [0x01b00b13#32, 0x01b00b93#32, 0x03500c13#32, 0x10a00c93#32]
shrincs_block setCBlock := symRun {} setCCode 0x2cac#64 5

def loopCCode : List (BitVec 32) := 0xe5058613#32 :: 0x000b0513#32 :: 0xee9ff0ef#32 :: stepCode

theorem loopC_head :
    decodeInstruction 0xe5058613#32 = some (.base (.ADDI .x12 .x11 3664#12)) ∧
    decodeInstruction 0x000b0513#32 = some (.base (.ADDI .x10 .x22 0#12)) ∧
    decodeInstruction 0xee9ff0ef#32 = some (.base (.JAL .x1 2096872#21)) ∧
    signExtend12 3664#12 = -W (8*54) ∧ signExtend12 0#12 = 0#64 ∧
    addr 0x2cbc 2 + signExtend21 2096872#21 = 0x2bac ∧
    ((addr 0x2cbc 2 + 4#64) &&& ~~~1#64) = addr 0x2cbc 3 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem loopC_spans : ∀ i < 8, widthAt 54 10 (0+i) = 54 ∧
    dpSpan 54 10 (0+i+1) + tog 27 53 i = dpSpan 54 10 (0+i+2) ∧ dpSpan 54 10 (0+i+2) ≠ 266 := by
  decide

theorem loopC_last : widthAt 54 10 (0+8) = 54 ∧ dpSpan 54 10 (0+8+1) + tog 27 53 8 = 266 := by
  decide

def lastCCode : List (BitVec 32) :=
  [0xe5058613#32, 0x1bc00513#32, 0xed1ff0ef#32,
   0xe5858613#32, 0x1bc00513#32, 0xec5ff0ef#32]

theorem lastC_calls : ∀ i < 2, Call lastCCode 0x2cd4 i 54 10 (9+i) := by
  intro i hi
  have h : i=0 ∨ i=1 := by omega
  rcases h with rfl | rfl
  · exact ⟨0xe5058613#32, 0x1bc00513#32, 0xed1ff0ef#32, 3664#12, 444#12, 2096848#21,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨0xe5858613#32, 0x1bc00513#32, 0xec5ff0ef#32, 3672#12, 444#12, 2096836#21,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem broad_length : (chunks 54 10 0 11).length = 16696 := by
  rw [size_sub]
  rfl

theorem broad_cycles : 4 + (groupCost 54 10 0 (8+1) + 3*(8+1)) + groupCost 54 10 9 2 = 33067 := by
  rfl

/-- At 0x18a4, in `bgs_verify`'s dead words (Yukon V13; RKursatV, submission b9562a43). -/
def handoffCode : List (BitVec 32) := [
  0x000010b7#32, 0x00408093#32, 0x00fa0137#32, 0x0cd0006f#32]
shrincs_block handoffBlock := symRun {} handoffCode 0x18a4#64 5

def handoffJCode : List (BitVec 32) := [0xf2cff06f#32]
shrincs_block handoffJBlock := symRun {} handoffJCode 0x2178#64 1

def foldExit : List (BitVec 32) := [0x7e10006f#32]
shrincs_block foldExitBlock := symRun {} foldExit 0x2074#64 2

def synthCode := runtimeCode ++ prepareCode ++ seedACode ++ setACode ++ loopACode ++ lastACode ++
  resumeBCode ++ tailBCode ++ resumeCCode ++ seedCCode ++ setCCode ++ loopCCode ++ lastCCode ++
  RankBoot.vsgCode

theorem synth_length : synthCode.length = 161 := by rfl

structure Schedule (im : Image) : Prop where
  engine : Engine im
  prepA : CodeAt im 0x1c24 prepACode
  prepB : CodeAt im 0x1cb8 prepBCode
  prepare : CodeAt im 0x2c48 prepareCode
  seedA : CodeAt im 0x2c4c seedACode
  setA : CodeAt im 0x2c54 setACode
  loopA : CodeAt im 0x2c5c loopACode
  lastA : CodeAt im 0x2c70 lastACode
  resumeB : CodeAt im 0x2c7c resumeBCode
  tailB : CodeAt im 0x2c84 tailBCode
  resumeC : CodeAt im 0x2c9c resumeCCode
  seedC : CodeAt im 0x2ca4 seedCCode
  setC : CodeAt im 0x2cac setCCode
  loopC : CodeAt im 0x2cbc loopCCode
  lastC : CodeAt im 0x2cd4 lastCCode
  ranks : CodeAt im 0x2cec RankBoot.vsgCode
  mid : CodeAt im 0x1f48 RankBoot.Tail.vmidCode
  fin : CodeAt im 0x215c RankBoot.Tail.vendCode
  early : CodeAt im 0x2900 RankBoot.Tail.vearlyCode
  late : CodeAt im 0x2b74 RankBoot.Tail.vlateCode
  handoffJ : CodeAt im 0x2178 handoffJCode
  headH : CodeAt im 0x1090 RankBoot.Tail.headH
  patchA : CodeAt im 0x13cc RankBoot.Tail.patchA
  patchB : CodeAt im 0x1448 RankBoot.Tail.patchB
  handoff : CodeAt im 0x18a4 handoffCode
  glueA : CodeAt im 0x1934 glueACode
  glueB : CodeAt im 0x2054 glueBCode

theorem schedule {im : Image} (hc : CodeAt im 0x2bac synthCode)
    (hga : CodeAt im 0x1934 glueACode) (hgb : CodeAt im 0x2054 glueBCode) (hh : CodeAt im 0x18a4 handoffCode)
    (hpa : CodeAt im 0x1c24 prepACode) (hpb : CodeAt im 0x1cb8 prepBCode)
    (hqh : CodeAt im 0x1090 RankBoot.Tail.headH) (hqa : CodeAt im 0x13cc RankBoot.Tail.patchA) (hqb : CodeAt im 0x1448 RankBoot.Tail.patchB)
    (hmid : CodeAt im 0x1f48 RankBoot.Tail.vmidCode) (hfin : CodeAt im 0x215c RankBoot.Tail.vendCode)
    (hea : CodeAt im 0x2900 RankBoot.Tail.vearlyCode) (hla : CodeAt im 0x2b74 RankBoot.Tail.vlateCode)
    (hhj : CodeAt im 0x2178 handoffJCode) : Schedule im :=
  ⟨engine (CodeAt.sub hc 0 39 (by decide)),
   hpa,
   hpb,
   CodeAt.sub hc 39 1 (by decide),
   CodeAt.sub hc 40 2 (by decide),
   CodeAt.sub hc 42 2 (by decide),
   CodeAt.sub hc 44 5 (by decide),
   CodeAt.sub hc 49 3 (by decide),
   CodeAt.sub hc 52 2 (by decide),
   CodeAt.sub hc 54 6 (by decide),
   CodeAt.sub hc 60 2 (by decide),
   CodeAt.sub hc 62 2 (by decide),
   CodeAt.sub hc 64 4 (by decide),
   CodeAt.sub hc 68 6 (by decide),
   CodeAt.sub hc 74 6 (by decide),
   CodeAt.sub hc 80 81 (by decide),
   hmid,
   hfin,
   hea,
   hla,
   hhj,
   hqh,
   hqa,
   hqb,
   hh,
   hga,
   hgb⟩


end ShrincsGolfCandidate.S2769.Machine.Vdp
