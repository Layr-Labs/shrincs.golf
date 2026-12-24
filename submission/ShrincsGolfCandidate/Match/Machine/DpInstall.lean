-- Modified 2026-12-17 (Yukon, PR 996 rank generator in the PR 1006 signer): the rank part is PR 996's (`RankBoot.sgCompact` at 0xfffb20); the install runs the entry words of the generator in place, its loop appended at 0x7810 and the tail unpacker (`sg_install_split`, 24,369 steps for 22,699): synthSteps 172,428 -> 174,098.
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
-- Modified 2026-12-16 (Yukon, two unpack passes): restore starts after the two unpack passes, from the table words at 0xff2970 and the rank stream at 0xfff520.
import ShrincsGolfCandidate.Match.Machine.DpJoin
import ShrincsGolfCandidate.Match.Machine.RankCwInstall
set_option debug.skipKernelTC true

/-! # Restore the signer suffix before installing the transform tables -/

namespace ShrincsGolfCandidate.S2769.Machine.DpBoot

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open NttBoot Survive WDp

set_option maxRecDepth 8000
set_option maxHeartbeats 1400000


variable {im : Image} {s t : MachineState} {pre : List Byte}

abbrev synthSteps := 174096

/-- Both scratch and reconstructed data are below the unchanged tail.
Handoff jumps to `0x7a00` (`dualCode`). -/
theorem restore (h : Schedule im) (hp : s.pc = 0x51b8)
    (empty : Blank s) (pre0 : DataAt (pre ++ FoldStream.dst) 0xff2970 s)
    (end0 : DataAt RankBoot.sgCompact 0xfffb20 s) (size : pre.length = 4896)
    (hloop : CodeAt im 0x78e0 (RankBoot.CwGen.sl 13 71)) (hback : CodeAt im 0x79fc [0x8ddfd06f#32]) :
    ∃ t, Steps im s synthSteps synthSteps t ∧ t.pc = 0x7a00 ∧
      DataAt (pre ++ FoldStream.dst ++ tables ++ fixedTail) 0xff2970 t ∧
      MemEqOutside [(0xfe05f0,0xfec5e0),(0xff2970,0x1000000)] s t := by
  have len : (pre ++ FoldStream.dst).length = 8400 := by
    rw [List.length_append,size,FoldStream.dst_len]
  obtain ⟨u,su,up,ur,ud,uz,pad,pref,um⟩ := copy_prefix h hp empty len pre0
  obtain ⟨v,uv,vp,vd,vm⟩ := tables_run h up ur ud uz pad
  have together : MemEqOutside [(0xfe05f0,0xfec5e0),(0xff2970,0xffcf70)] s v := by
    intro x hx
    simp at hx
    exact (vm x (by simp [scratch];omega)).trans (um x (by simp [scratch];omega))
  have d := vm.keep pref (by decide) (by rw [len]) (by decide)
  have r := joinData d vd (by rw [len]) (by rw [len])
  have packed : DataAt RankBoot.sgCompact 0xfffb20 v := by
    apply keep_data end0 _ (by rw [RankBoot.sgCompact_len];decide)
    intro x hx _
    exact together x (by simp;omega)
  obtain ⟨w,vw,wp,fin,wf⟩ := RankBoot.sg_install_split h.rankEntry h.rankJump hloop hback h.rankFin h.rankTail vp packed
  have hho : CodeAt im 0x535c [0x6a40206f#32] := CodeAt.sub h.handoff 0 1 (by decide)
  have wt := symRun_sound handoffBlock hho w wp trivial
  have saved : DataAt (pre ++ FoldStream.dst ++ tables) 0xff2970 w := by
    apply keep_data r _ (by rw [List.length_append,len,table_bytes];decide)
    intro x _ hi
    rw [List.length_append,len,table_bytes] at hi
    exact wf x (by simp;omega)
  have frame : MemEqOutside [(0xfe05f0,0xfec5e0),(0xff2970,0x1000000)] s w := by
    intro x hx
    simp at hx
    exact (wf x (by simp;omega)).trans (together x (by simp;omega))
  have a := joinData saved fin (by rw [List.length_append,len,table_bytes])
    (by rw [List.length_append,len,table_bytes])
  exact ⟨_,((su.trans uv).trans vw).trans wt,rfl,a,frame⟩

end ShrincsGolfCandidate.S2769.Machine.DpBoot
