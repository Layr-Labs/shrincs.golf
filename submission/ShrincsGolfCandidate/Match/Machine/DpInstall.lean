-- Modified 2026-12-17 (Yukon, link U3): sign boot row/emit routine (15 words) moved into never-executed sign padding at 0x2414; base Yukon link U2 on Sikloon-btc PR 1002 (725df6cd), itself from PR 1000, PiHiker PR 993, PR 984 and matejbester PR 974.
-- Modified 2026-12-17 (Yukon, link U1 = our T3): signer row-call block as counted loops; orphan LzTape.lean removed; base Sikloon-btc PR 1002 (725df6cd), itself from PR 1000, PiHiker PR 993, PR 984 and matejbester PR 974.
-- Modified 2026-12-17 (Yukon, signer tail as a third unpack pass): the rank install ends with the third unpack pass (`RankBoot.sg_install3`, at most 39,924 steps) reading `LzSg.top` at 0xfff7b0 and the loop in the slot at 0x17a4; restore is bounded: synthSteps 174,062 -> 189,619.
-- Modified 2026-12-17 (Yukon, rank tables generated at start-up on PR 993): the rank tables come from PR 996's generator (`RankBoot.sg_install`, 24,367 steps in place of 22,699) reading the 1,248-byte rank part at 0xfffb20; synthSteps 172,394 -> 174,062.
-- Modified 2026-12-17 (Yukon, two unpack passes on PR 993): restore starts at 0x7884 after the two unpack passes, from the table words at 0xff2970 and the rank stream at 0xfff520; 9,454 fewer steps without the window decoder.
-- Modified 2026-12-17 (Yukon, quad routine for the digits 7..10): the signer packer is 12 words shorter; lengths, sizes and the addresses of the generator behind it follow.
-- Modified 2026-12-17 (Yukon, quad routine shared with the chain loop): the signer packer is 22 words shorter; lengths, sizes and the addresses of the generator behind it follow.
-- Modified 2026-12-17 (Yukon, packed path quads): the signer packer is 84 words shorter; lengths, sizes and the addresses of the generator behind it follow.
-- Modified 2026-12-17 (Yukon, helper moves on PR 993): muladd and emit_var leave the packer for the never-executed padding at 0x651c and 0x1e94, as in PR 989; the packer is 25 words shorter.
-- Modified 2026-12-17 (Yukon, hole fill on PR 993): carry, reread and fOpen move into never-executed padding (0x61d4, 0x6694, 0x1c48) as in the hole-fill layout of PR 989; the signer tail is 96 words shorter.
-- Modified 2026-12-17 (Yukon, chunk join): the signer header is 80 words shorter; the packer address, lengths, sizes and the addresses of the generator behind it follow.
-- Modified 2026-12-17 (Yukon, shared route tails): the signer packer is 96 words shorter; lengths, sizes and the addresses of the generator behind it follow.
-- Modified 2026-12-16 by PiHiker for the shared scan and path decoder.
-- PiHiker, 2026-12-16. Share the signer conversion loop and fit two startup routines in the released slots.
-- PiHiker, 2026-12-16. Pack the route operands into a single LUI and share the decoder.
-- Modified 2026-12-16 by PiHiker. Share two chain call streams and relocate the signer after 0x3010.
-- Modified 2026-12-16 by PiHiker. Store the rank runs as keys to a two-byte dictionary.
-- Modified 2026-12-16 by PiHiker. Restore 1050 table words through the aligned byte-index window.
-- Modified 2026-12-16 by PiHiker. Decode the shared fold dictionary in memory.
-- Modified 2026-12-16 by PiHiker. Pack signer rounds contiguously and relink their callers.
-- Modified 2026-12-16 by PiHiker. Decode the shared fold dictionary in memory.
import ShrincsGolfCandidate.Match.Machine.DpJoin

/-! # Restore the signer suffix before installing the transform tables -/

namespace ShrincsGolfCandidate.S2769.Machine.DpBoot

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open NttBoot Survive WDp

set_option maxRecDepth 8000
set_option maxHeartbeats 1400000


variable {im : Image} {s t : MachineState} {pre : List Byte}

abbrev synthSteps := 189653

/-- Both scratch and reconstructed data are below the unchanged tail.
The original last eight bytes of the padded NTT table remain zero. -/
theorem restore (h : Schedule im) (hslot : CodeAt im 0x17a4 LzSg.slotCode) (hp : s.pc = 0x7848)
    (empty : Blank s) (pre0 : DataAt SigWindow.dst 0xff2970 s)
    (end0 : DataAt LzSg.top 0xfff7b0 s) (size : pre.length = 4896)
    (full : pre ++ FoldStream.dst = SigWindow.dst) :
    ∃ t k, k ≤ synthSteps ∧ Steps im s k k t ∧ t.pc = 0x1584 ∧
      t.getReg .x2 = W 0xff2970 ∧ t.getMem (W (0xfe05f0+74616)) = 0#64 ∧
      DataAt (pre ++ FoldStream.dst ++ tables ++ fixedTail) 0xff2970 t ∧
      MemEqOutside [(0xfe05f0,0x1000000)] s t := by
  have hloop : CodeAt im 0x17b8 Lz.lzLoopCode := CodeAt.sub hslot 5 26 (by decide)
  have hret : CodeAt im 0x1820 LzSg.retCode := CodeAt.sub hslot 31 1 (by decide)
  have len : (pre ++ FoldStream.dst).length = 8400 := by
    rw [List.length_append,size,FoldStream.dst_len]
  obtain ⟨u,su,up,ur,ud,uz,pad,pref,um⟩ := copy_prefix h hp empty pre0
  rw [← full] at pref
  obtain ⟨v,uv,vp,vd,vm⟩ := tables_run h up ur ud uz pad
  have together : MemEqOutside [(0xfe05f0,0xffcf70)] s v := by
    intro x hx
    simp at hx
    exact (vm x (by simp [scratch];omega)).trans (um x (by simp [scratch];omega))
  have padOk : v.getMem (W (0xfe05f0+74616)) = 0#64 := by
    refine (vm _ ?_).trans ((um _ ?_).trans (empty _ (by decide) (by decide))) <;>
      simp [scratch,W]
  have d := vm.keep pref (by decide) (by rw [len]) (by decide)
  have r := joinData d vd (by rw [len]) (by rw [len])
  have packed : DataAt LzSg.top 0xfff7b0 v := by
    apply keep_data end0 _ (by rw [LzSg.top_length];decide)
    intro x hx _
    exact together x (by simp;omega)
  obtain ⟨w,k,hk,vw,wp,fin,wf⟩ := RankBoot.sg_install3 h.ranks hloop hret vp packed
  have wt := symRun_sound handoffBlock h.handoff w wp trivial
  have saved : DataAt (pre ++ FoldStream.dst ++ tables) 0xff2970 w := by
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
  have h3 : handoffBlock.res.steps = 3 := rfl
  exact ⟨_,_,(by unfold synthSteps; omega),((su.trans uv).trans vw).trans wt,rfl,rfl,
    (wf _ (by simp [W])).trans padOk,a,frame⟩

end ShrincsGolfCandidate.S2769.Machine.DpBoot
