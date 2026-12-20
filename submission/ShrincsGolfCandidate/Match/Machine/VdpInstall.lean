-- Modified 2026-12-19 (Yukon, merge M10: RKursatV's verifier from PR 1042 (0ba8e4cd) on prasincs's PR 1043 (858159ac)): this file is the PR 1042 version, for RKursatV's verifier (2,224 code words + 736 data bytes = 9,632 bytes); it replaces the PR 1043 version together with its header lines.
-- Modified 2026-12-19 (Yukon, verify T2): `restore` starts at 0x1d14 with the two fold tables in place; synthSteps 93,558.
-- Modified 2026-12-19 (Yukon, verify V2): the restore takes 97,069 steps.
-- Modified 2026-12-19 (Yukon, verify V1): the restore takes 97,066 steps (was 106,825).
-- Modified 2026-12-18 (Yukon, merge M8: RKursatV's verifier from PR 1029 (b9562a43)): this file is RKursatV's PR 1029 version (verify foldhole, tramp and psplit); verifier 2,371 code words + 960 data bytes = 10,444 bytes.
-- Modified 2026-12-18 (Yukon, verify psplit): the restore starts at 0x1c80 and takes two more steps (106,825).
-- Modified 2026-12-18 (Yukon, verify tramp): the handoff jump at 0x3404 adds one step (106,823).
-- Modified 2026-12-18 (Yukon, P6 = Y6 on PR 1016: verifier info rows as a byte stream): the verifier's rank part is at 0xfffd48; `RankBoot.vsg_install` takes 25,879 steps: synthSteps 106,822; the verifier stores the 72 info rows as header nibbles and big-endian bytes (cut C5): disk 960 bytes at 0xfffc40, verifier 10,528 bytes.
-- Modified 2026-12-18 (Yukon, P3 = Y3 on PR 1016: verifier rounds generator): the verifier's rank part is at 0xfffc78; `RankBoot.vsg_install` takes 24,291 steps: synthSteps 105,234; the verifier stores round rows 0, 1, 2 and 14 and generates rows 3..13 at start-up (cut C3): disk 1,440 bytes at 0xfffa60, verifier 10,912 bytes.
-- Modified 2026-12-18 (Yukon, P2 = Y2 on PR 1016: verifier info rows copy): the verifier's rank part is at 0xfffc20; `RankBoot.vsg_install` takes 24,297 steps: synthSteps 105,240; the verifier stores info rows 0..31 and 48..71 and copies rows 32..47 from rows 0..15 at start-up (cut C4): disk 1,520 bytes at 0xfffa10, verifier 10,952 bytes.
-- Modified 2026-12-18 (Yukon, P1 = Y1 on PR 1016: verifier divisor fill): the fold stream (0xfff630) and the verifier's rank part (`RankBoot.vsgCompact`, 0xfffba0) are separate inputs; the rank tables come from `RankBoot.vsg_install` (24,306 steps): synthSteps 105,310 -> 105,249; the verifier stores divisors 0..9, 41, 42 and fills the 32 equal cells 9..40 at start-up (cut C2): disk 1,648 bytes at 0xfff990, verifier 11,016 bytes.
-- Modified 2026-12-17 (Yukon, PR 996 rank generator in the PR 1006 verifier): the decoded fold stream starts at 0xfff630 and the 1,248-byte rank part (`RankBoot.sgCompact`) at 0xfffb20; the rank tables come from PR 996's generator (`RankBoot.sg_install`, 24,367 steps for 22,699) and the quad loop is 2,640 steps shorter: synthSteps 106,282 -> 105,310.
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
-- Modified 2026-12-16 by PiHiker. The short verifier restores the flat layout before reading the signature.
import ShrincsGolfCandidate.Match.Machine.VdpJoin

namespace ShrincsGolfCandidate.S2769.Machine.Vdp

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open NttBoot Survive WDp
open DpBoot (saved ScanRegs Apart read_away Pad CellRow scratch window runVal pad_write
  segment emit_segment spanBounds segment_length last)

set_option maxRecDepth 8000
set_option maxHeartbeats 1800000

open DpBoot (tables fixedTail split_data table_bytes tail_len)

variable {im : Image} {s t : MachineState}

abbrev synthSteps := 93601

theorem restore (h : Schedule im) (hp : s.pc = 0x1d14) (r9 : s.getReg .x9 = W 0xff4a40)
    (empty : Blank s) (pre0 : DataAt FoldStream.dst 0xff3c90 s)
    (end0 : DataAt RankBoot.vsgCompact 0xfffd48 s) :
    ∃ t, Steps im s synthSteps synthSteps t ∧ t.pc = 0x2210 ∧
      t.getReg .x1 = 0x1004 ∧ t.getReg .x2 = 0xfa0000 ∧
      DataAt (FoldStream.dst ++ tables ++ fixedTail) 0xff3c90 t ∧
      MemEqOutside [(0xfe05f0,0x1000000)] s t := by
  have len := FoldStream.dst_len
  obtain ⟨u,su,up,ur,ud,uz,pad,emp,pref,um⟩ := copy_prefix h hp r9 empty pre0
  obtain ⟨v,uv,vp,vd,vm⟩ := tables_run h up ur ud uz pad emp
  have together : MemEqOutside [(0xfe05f0,0xffcf70)] s v := by
    intro x hx
    simp at hx
    exact (vm x (by simp [scratch];omega)).trans (um x (by simp [scratch];omega))
  have d := vm.keep pref (by decide) (by rw [len]) (by decide)
  have r := joinData d vd (by rw [len]) (by rw [len])
  have packed : DataAt RankBoot.vsgCompact 0xfffd48 v := by
    apply keep_data end0 _ (by rw [RankBoot.vsgCompact_len];decide)
    intro x hx _
    exact together x (by simp;omega)
  obtain ⟨w,vw,wp,fin,wf⟩ := RankBoot.vsg_install h.ranks vp packed
  have wj := symRun_sound handoffJumpBlock h.handoffJ w wp trivial
  have wt := symRun_sound handoffBlock h.handoff (handoffJumpBlock.res.toState w) rfl trivial
  have saved : DataAt (FoldStream.dst ++ tables) 0xff3c90 w := by
    apply keep_data r _ (by rw [List.length_append,len,table_bytes];decide)
    intro x _ hi
    rw [List.length_append,len,table_bytes] at hi
    exact wf x (by simp;omega)
  have frame : MemEqOutside [(0xfe05f0,0x1000000)] s w := by
    intro x hx
    simp at hx
    exact (wf x (by simp;omega)).trans (together x (by simp;omega))
  have a := joinData saved fin (by rw [List.length_append,len,table_bytes])
    (by rw [List.length_append,len,table_bytes])
  exact ⟨_,((su.trans uv).trans vw).trans (wj.trans wt),rfl,rfl,rfl,a,frame⟩


end ShrincsGolfCandidate.S2769.Machine.Vdp
