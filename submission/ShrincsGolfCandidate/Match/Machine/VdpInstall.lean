-- Modified 2026-12-18 (Yukon, merge M9: kasimir47's verifier from PR 1035 (6439128f)): this file is kasimir47's PR 1035 version (verifier 2,256 code words + 1,296 data bytes = 10,320 bytes), on RKursatV's signer from PR 1037 (92501051).
-- Modified 2026-12-17. Relocate verifier startup by 70 words for the shorter fold of yukonautominer PR 1012.
-- Modified 2026-12-17. Adapt the bounded verifier rows from sharpbound PR 1010 to the PR 1008 rank generator and PR 998 fold generator.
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

abbrev synthSteps := 81385

theorem restore (h : Schedule im) (hp : s.pc = 0x2ffc)
    (empty : Blank s) (pre0 : DataAt FoldStream.dst 0xff3c90 s)
    (end0 : DataAt RankBoot.sgCompact 0xfffb20 s) :
    ∃ t, Steps im s synthSteps synthSteps t ∧ t.pc = 0x2210 ∧
      t.getReg .x1 = 0x1004 ∧ t.getReg .x2 = 0xfa0000 ∧
      DataAt (FoldStream.dst ++ tables ++ fixedTail) 0xff3c90 t ∧
      MemEqOutside [(0xfe05f0,0x1000000)] s t := by
  have len := FoldStream.dst_len
  obtain ⟨u,su,up,ur,ud,uz,pad,tc,pref,um⟩ := copy_prefix h hp empty pre0
  obtain ⟨v,uv,vp,vd,vm⟩ := tables_run h up ur ud uz pad tc
  have together : MemEqOutside [(0xfe05f0,0xffcf70)] s v := by
    intro x hx
    simp at hx
    exact (vm x (by simp [scratch];omega)).trans (um x (by simp [scratch];omega))
  have d := vm.keep pref (by decide) (by rw [len]) (by decide)
  have r := joinData d vd (by rw [len]) (by rw [len])
  have packed : DataAt RankBoot.sgCompact 0xfffb20 v := by
    apply keep_data end0 _ (by rw [RankBoot.sgCompact_len];decide)
    intro x hx _
    exact together x (by simp;omega)
  obtain ⟨w,vw,wp,fin,wf⟩ := RankBoot.sg_install h.ranks vp packed
  have wt := symRun_sound handoffBlock h.handoff w wp trivial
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
  exact ⟨_,((su.trans uv).trans vw).trans wt,rfl,rfl,rfl,a,frame⟩


end ShrincsGolfCandidate.S2769.Machine.Vdp
