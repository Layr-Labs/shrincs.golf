-- Modified 2026-12-17 (Yukon, link T2 = our S3): verifier rank tables generated at boot, after yukonautominer's RankCwGen (submission d3e68eb1, PR 996); base Yukon link T1 on Sikloon-btc PR 1000 (215bf696), itself from PiHiker PR 993, PR 984 and matejbester PR 974.
-- Modified 2026-12-17 (Yukon, link T1 = our S2/P3+P4): verifier row-call block as counted loops; base Sikloon-btc PR 1000 (215bf696), itself from PiHiker PR 993, PR 984 and matejbester PR 974.
-- Modified 2026-12-17 (Yukon, pad chain on PR 993): the verifier code behind the path core moved down by 50 words; addresses and jump words follow.
-- Modified 2026-12-17 (Yukon, path links on PR 993): the verifier code behind the path routes moved down by 164 words; addresses and jump words follow.
-- PiHiker 2026-12-16. Share verifier chain setup just before the two walk loops.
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

abbrev synthSteps := 107950

theorem restore (h : Schedule im) (hp : s.pc = 0x3b6c) (hr : s.getReg .x2 = W 0xfff630)
    (empty : Blank s) (ld : DataAt (FoldStream.src ++ RankBoot.cwCompact) 0xfff630 s) :
    ∃ t, Steps im s synthSteps synthSteps t ∧ t.pc = 0x2210 ∧
      t.getReg .x1 = 0x1004 ∧ t.getReg .x2 = 0xfa0000 ∧
      DataAt (FoldStream.dst ++ tables ++ fixedTail) 0xff3c90 t ∧
      MemEqOutside [(0xfe05f0,0x1000000)] s t := by
  have len := FoldStream.dst_len
  obtain ⟨pre0,end0⟩ := split_data (b:=0xfffb20) ld
    (by rw [FoldStream.src_len]) (by rw [FoldStream.src_len])
  obtain ⟨u,su,up,ur,ud,uz,pad,pref,um⟩ := copy_prefix h hp hr empty pre0
  obtain ⟨v,uv,vp,vd,vm⟩ := tables_run h up ur ud uz pad
  have together : MemEqOutside [(0xfe05f0,0xffcf70)] s v := by
    intro x hx
    simp at hx
    exact (vm x (by simp [scratch];omega)).trans (um x (by simp [scratch];omega))
  have d := vm.keep pref (by decide) (by rw [len]) (by decide)
  have r := joinData d vd (by rw [len]) (by rw [len])
  have packed : DataAt RankBoot.cwCompact 0xfffb20 v := by
    apply keep_data end0 _ (by rw [RankBoot.cwCompact_len];decide)
    intro x hx _
    exact together x (by simp;omega)
  obtain ⟨w,vw,wp,fin,wf⟩ := RankBoot.cwInstall h.ranks vp packed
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
