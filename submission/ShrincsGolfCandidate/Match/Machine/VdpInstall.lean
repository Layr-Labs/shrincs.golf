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
abbrev synthSteps := 93558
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
