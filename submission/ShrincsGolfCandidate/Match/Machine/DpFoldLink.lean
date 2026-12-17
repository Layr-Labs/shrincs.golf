import ShrincsGolfCandidate.Match.Machine.DpLink
import ShrincsGolfCandidate.Match.Machine.FoldGen

/-! # Signer fold table synthesis and boot startup (`DpFoldLink`)

Bridges `DpBoot.Schedule` (`DpSchedule`/`DpLink`) with `FoldGen.tabCode` (`FoldGen`)
without introducing an import cycle through `IfaceSign -> TreeLeaf -> TreeAll -> FoldGen`.
-/

namespace ShrincsGolfCandidate.S2769.Machine.DpBoot

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open ShrincsGolfCandidate.S2795.Machine.MemPreds
open ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open NttBoot Survive WDp
open ShrincsGolfCandidate.S2769.Machine.Survive.Fold91 (row91)

set_option maxRecDepth 8000
set_option maxHeartbeats 1400000

theorem foldTabCode_eq : foldTabCode = FoldGen.tabCode := rfl

theorem sgFoldDesc_odd (i : Nat) (hi : i < 9) :
    (extractHalfword (bytesToWordLE ((sgFoldDesc.drop (8 * (i / 4))).take 8)) (i % 4)).toNat =
      FoldGen.descOdd.getD i 0 := by
  interval_cases i <;> decide

theorem sgFoldDesc_even (i : Nat) (hi : i < 9) :
    (extractHalfword (bytesToWordLE ((sgFoldDesc.drop (8 * ((9 + i) / 4))).take 8)) ((9 + i) % 4)).toNat =
      FoldGen.descEven.getD i 0 := by
  interval_cases i <;> decide

theorem foldStream_eq :
    FoldStream.dst = paddedFoldTable (row91 1) ++ paddedFoldTable (row91 0) := by
  decide +kernel

/-- Synthesize `FoldStream.dst` (`RO_FOLD_ODD` + `RO_FOLD_EVEN`, 3,504 B) at `0xff3c90..0xff4a40`
from the 40-byte descriptor header at `0xfff140` via `FoldGen.tabCode` at `0x7b10`. -/
theorem fold_run {im : Image} {s : MachineState} (h : Schedule im)
    (hp : s.pc = 0x79dc) (hd : DataAt sgFoldDesc 0xfff140 s) :
    ∃ t, Steps im s (13 + FoldGen.tabSteps 43 + FoldGen.tabSteps 54)
        (13 + FoldGen.tabCycles 43 + FoldGen.tabCycles 54) t ∧
      t.pc = 0x7a10 ∧ DataAt FoldStream.dst 0xff3c90 t ∧
      MemEqOutside [(0xff3c90, 0xff4a40)] s t := by
  have hmem : MEMORY_BYTES = 2 ^ 24 := rfl
  have hcT : CodeAt im 0x7b10 FoldGen.tabCode := by rw [← foldTabCode_eq]; exact h.foldTab
  have hc1 : CodeAt im 0x79dc foldPre1Code := CodeAt.sub h.foldGlue 0 8 (by decide)
  have hc2 : CodeAt im 0x7a00 foldPre2Code := CodeAt.sub h.foldGlue 9 2 (by decide)
  have hr1 := symRun_sound foldPre1Block hc1 s hp (by simp only [foldPre1Block.res, Result.obligs, Oblig.all])
  let u1 := foldPre1Block.res.toState s
  have hu1_pc : u1.pc = 0x79fc#64 := rfl
  have hu1_mem : ∀ a, u1.getMem a = s.getMem a :=
    SymState.memEq_of_nil (st := foldPre1Block.res.st) rfl s _
  have hu1_2 : u1.getReg .x2 = W 0xfff140 := rfl
  have hu1_10 : u1.getReg .x10 = W 0xff3c90 := rfl
  have hu1_30 : u1.getReg .x30 = W 32768 := rfl
  have hu1_31 : u1.getReg .x31 = W 72 := rfl
  have hu1_12 : u1.getReg .x12 = W 42 := rfl
  have hu1_13 : u1.getReg .x13 = W 7 := rfl
  have hf1 : fetch im u1 = some (.base (.JAL .x1 276#21)) := by
    rw [CodeAt.fetch_at h.foldGlue 8 0x114000ef#32 rfl u1 (by rw [hu1_pc]; rfl)]; rfl
  have hj1 := FoldGen.BootNtt.Steps.of_jal_reg hf1
  let u2 := (u1.setReg .x1 (u1.pc + 4#64)).setPC (u1.pc + signExtend21 276#21)
  have hu2_pc : u2.pc = 0x7b10#64 := by show u1.pc + signExtend21 276#21 = _; rw [hu1_pc]; rfl
  have hu2_ra : u2.getReg .x1 = 0x7a00#64 := by
    simp only [u2, MachineState.getReg_setPC]; rw [MachineState.getReg_setReg_eq (by decide), hu1_pc]; rfl
  have hu2_reg : ∀ x, x ≠ .x1 → u2.getReg x = u1.getReg x := fun x hx => by
    simp only [u2, MachineState.getReg_setPC]; exact MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hx)
  have hu2_mem : ∀ a, u2.getMem a = s.getMem a := fun a => hu1_mem a
  have hdesc1 : ∀ i < 9, (u2.getHalfword (W (0xfff140 + 2 * i))).toNat = FoldGen.descOdd.getD i 0 := by
    intro i hi
    have e0 : u2.getHalfword (W (0xfff140 + 2 * i)) = s.getHalfword (W (0xfff140 + 2 * i)) := by
      unfold MachineState.getHalfword; rw [hu2_mem]
    rw [e0, FoldGen.half_of_dataAt hd (by decide) (by rw [sgFoldDesc_length]; decide) i
      (by rw [sgFoldDesc_length]; omega), sgFoldDesc_odd i hi]
  obtain ⟨u3, hr3, hu3_pc, hw3, hu3_10, hu3_2, hu3_pres⟩ :=
    FoldGen.tab_run hcT (m := 7) (w := 43) (base := 0xff3c90) (dp := 0xfff140)
      (ds := FoldGen.descOdd) (by decide) (by decide) (by decide) rfl (by decide) (by decide)
      (by decide) (by decide) (by decide) u2 hu2_pc
      ((hu2_reg .x2 (by decide)).trans hu1_2) ((hu2_reg .x10 (by decide)).trans hu1_10)
      ((hu2_reg .x12 (by decide)).trans hu1_12) ((hu2_reg .x13 (by decide)).trans hu1_13)
      ((hu2_reg .x30 (by decide)).trans hu1_30) ((hu2_reg .x31 (by decide)).trans hu1_31) hdesc1
  have hu3_pc' : u3.pc = 0x7a00#64 := by rw [hu3_pc, hu2_ra]; rfl
  have hr4 := symRun_sound foldPre2Block hc2 u3 hu3_pc' (by simp only [foldPre2Block.res, Result.obligs, Oblig.all])
  let u4 := foldPre2Block.res.toState u3
  have hu4_pc : u4.pc = 0x7a08#64 := rfl
  have hu4_mem : ∀ a, u4.getMem a = u3.getMem a :=
    SymState.memEq_of_nil (st := foldPre2Block.res.st) rfl u3 _
  have hu4_pres : RegsPreserved [.x12, .x13] u3 u4 :=
    SymState.regsPreserved (st := foldPre2Block.res.st) rfl u3 _
  have hu4_12 : u4.getReg .x12 = W 53 := rfl
  have hu4_13 : u4.getReg .x13 = W 6 := rfl
  have hf2 : fetch im u4 = some (.base (.JAL .x1 264#21)) := by
    rw [CodeAt.fetch_at h.foldGlue 11 0x108000ef#32 rfl u4 (by rw [hu4_pc]; rfl)]; rfl
  have hj2 := FoldGen.BootNtt.Steps.of_jal_reg hf2
  let u5 := (u4.setReg .x1 (u4.pc + 4#64)).setPC (u4.pc + signExtend21 264#21)
  have hu5_pc : u5.pc = 0x7b10#64 := by show u4.pc + signExtend21 264#21 = _; rw [hu4_pc]; rfl
  have hu5_ra : u5.getReg .x1 = 0x7a0c#64 := by
    simp only [u5, MachineState.getReg_setPC]; rw [MachineState.getReg_setReg_eq (by decide), hu4_pc]; rfl
  have hu5_reg : ∀ x, x ≠ .x1 → u5.getReg x = u4.getReg x := fun x hx => by
    simp only [u5, MachineState.getReg_setPC]; exact MachineState.getReg_setReg_ne _ _ _ _ (Ne.symm hx)
  have hu5_mem : ∀ a, u5.getMem a = u3.getMem a := fun a => hu4_mem a
  have hlenOdd : (FoldGen.tabCells 7 43 FoldGen.descOdd).length = 388 := by
    rw [FoldGen.tabCells_length _ _ _ (by decide)]; rfl
  have hlenEven : (FoldGen.tabCells 6 54 FoldGen.descEven).length = 487 := by
    rw [FoldGen.tabCells_length _ _ _ (by decide)]; rfl
  have hdesc2 : ∀ i < 9, (u5.getHalfword (W (0xfff152 + 2 * i))).toNat = FoldGen.descEven.getD i 0 := by
    intro i hi
    have e0 : u5.getHalfword (W (0xfff152 + 2 * i)) = u3.getHalfword (W (0xfff152 + 2 * i)) := by
      unfold MachineState.getHalfword; rw [hu5_mem]
    have e1 : u3.getHalfword (W (0xfff152 + 2 * i)) = u2.getHalfword (W (0xfff152 + 2 * i)) :=
      hw3.half (by omega) (by omega) (Or.inr (by rw [hlenOdd]; omega))
    have e2 : u2.getHalfword (W (0xfff152 + 2 * i)) = s.getHalfword (W (0xfff140 + 2 * (9 + i))) := by
      unfold MachineState.getHalfword; rw [hu2_mem, show 0xfff152 + 2 * i = 0xfff140 + 2 * (9 + i) by omega]
    rw [e0, e1, e2, FoldGen.half_of_dataAt hd (by decide) (by rw [sgFoldDesc_length]; decide) (9 + i)
      (by rw [sgFoldDesc_length]; omega), sgFoldDesc_even i hi]
  obtain ⟨u6, hr6, hu6_pc, hw6, hu6_10, -, -⟩ :=
    FoldGen.tab_run hcT (m := 6) (w := 54) (base := 0xff42a0) (dp := 0xfff152)
      (ds := FoldGen.descEven) (by decide) (by decide) (by decide) rfl (by decide) (by decide)
      (by decide) (by decide) (by decide) u5 hu5_pc
      ((hu5_reg .x2 (by decide)).trans ((hu4_pres .x2 (by decide)).trans hu3_2))
      ((hu5_reg .x10 (by decide)).trans ((hu4_pres .x10 (by decide)).trans hu3_10))
      ((hu5_reg .x12 (by decide)).trans hu4_12) ((hu5_reg .x13 (by decide)).trans hu4_13)
      ((hu5_reg .x30 (by decide)).trans ((hu4_pres .x30 (by decide)).trans ((hu3_pres .x30 (by decide)).trans ((hu2_reg .x30 (by decide)).trans hu1_30))))
      ((hu5_reg .x31 (by decide)).trans ((hu4_pres .x31 (by decide)).trans ((hu3_pres .x31 (by decide)).trans ((hu2_reg .x31 (by decide)).trans hu1_31))))
      hdesc2
  have hu6_pc' : u6.pc = 0x7a0c#64 := by rw [hu6_pc, hu5_ra]; rfl
  have hf3 : fetch im u6 = some (.base (.SW .x10 .x0 0#12)) := by
    rw [CodeAt.fetch_at h.foldGlue 12 0x00052023#32 rfl u6 (by rw [hu6_pc']; rfl)]; rfl
  have hr7 := FoldGen.step_sw hf3 (p := 0xff4a3c) (v := 0)
    (by rw [hu6_10]; exact BitVec.add_zero _) rfl (by decide) (by decide)
  let u7 := (u6.setWord32 (BitVec.ofNat 64 0xff4a3c) (BitVec.ofNat 32 0)).setPC (u6.pc + 4)
  have hu7_pc' : u7.pc = 0x7a10#64 := by show u6.pc + 4 = _; rw [hu6_pc']; rfl
  have hw7 : FoldGen.Wrote u6 u7 0xff4a3c [0] :=
    (FoldGen.Wrote.one u6 (by decide) (by decide) (show 0 < 2 ^ 32 by decide)).congr
      (fun _ => MachineState.getMem_setPC)
  have hwEven : FoldGen.Wrote u5 u7 0xff42a0 (FoldGen.tabCells 6 54 FoldGen.descEven ++ [0]) :=
    hw6.append (by rw [hlenEven]; exact hw7) (by decide) (by rw [hlenEven]; decide)
  have hodd : DataAt (paddedFoldTable (row91 1)) 0xff3c90 u7 := by
    rw [← FoldGen.tabWords_odd1]
    apply FoldGen.dataAt_of_cells _ (by decide) (by rw [hlenOdd]; decide)
    intro g hg
    have h1 := hwEven.out (0xff3c90 + 4 * g) (by omega) (by omega) (Or.inl (by rw [hlenOdd] at hg; omega))
    have h2 : FoldGen.w32 u5 (0xff3c90 + 4 * g) = FoldGen.w32 u3 (0xff3c90 + 4 * g) :=
      FoldGen.w32_congr hu5_mem _
    rw [h1, h2]
    exact hw3.cells g hg
  have heven : DataAt (paddedFoldTable (row91 0)) 0xff42a0 u7 := by
    rw [← FoldGen.tabWords_even]
    exact FoldGen.dataAt_of_cells hwEven.cells (by decide)
      (by rw [List.length_append, hlenEven]; decide)
  have hfold : DataAt FoldStream.dst 0xff3c90 u7 := by
    rw [foldStream_eq]
    have hlen1 : (paddedFoldTable (row91 1)).length = 1552 := by
      rw [← FoldGen.tabWords_odd1, FoldGen.wordsLE_length', FoldGen.pairWords_length, hlenOdd]
    exact joinData hodd heven (by rw [hlen1]) (by rw [hlen1])
  have hsteps : Steps im s (13 + FoldGen.tabSteps 43 + FoldGen.tabSteps 54)
      (13 + FoldGen.tabCycles 43 + FoldGen.tabCycles 54) u7 :=
    Steps.of_eq ((((((hr1.trans hj1).trans hr3).trans hr4).trans hj2).trans hr6).trans hr7)
      (by simp only [foldPre1Block.res, foldPre2Block.res]; omega)
      (by simp only [foldPre1Block.res, foldPre2Block.res]; omega)
  refine ⟨u7, hsteps, hu7_pc', hfold, ?_⟩
  intro q hq
  have hq' : q.toNat < 0xff3c90 ∨ 0xff4a40 ≤ q.toNat := by simpa using hq
  have hEvenOut : u7.getMem q = u5.getMem q :=
    hwEven.keys q (by
      rw [List.length_append, hlenEven]
      change q.toNat < 0xff42a0 ∨ 0xff4a40 ≤ q.toNat
      omega)
  have hOddOut : u3.getMem q = u2.getMem q :=
    hw3.keys q (by
      rw [hlenOdd]
      change q.toNat < 0xff3c90 ∨ 0xff42a0 ≤ q.toNat
      omega)
  rw [hEvenOut, hu5_mem, hOddOut, hu2_mem]

abbrev synthSteps := 172394 + (13 + FoldGen.tabSteps 43 + FoldGen.tabSteps 54)
abbrev synthCycles := 172394 + (13 + FoldGen.tabCycles 43 + FoldGen.tabCycles 54)

theorem restore {im : Image} {s : MachineState} {pre : List Byte}
    (h : Schedule im) (hp : s.pc = 0x7884)
    (empty : Blank s) (pre0 : DataAt (SigWindow.dst.take 4896) 0xff2970 s)
    (desc0 : DataAt sgFoldDesc 0xfff140 s)
    (end0 : DataAt RankBoot.compact 0xfff520 s) (size : pre.length = 4896)
    (full : pre ++ FoldStream.dst = SigWindow.dst) :
    ∃ t, Steps im s synthSteps synthCycles t ∧ t.pc = 0x1584 ∧
      t.getReg .x2 = W 0xff2970 ∧ t.getMem (W (0xfe05f0+74616)) = 0#64 ∧
      DataAt (pre ++ FoldStream.dst ++ tables ++ fixedTail) 0xff2970 t ∧
      MemEqOutside [(0xfe05f0,0x1000000)] s t := by
  have len : (pre ++ FoldStream.dst).length = 8400 := by
    rw [List.length_append,size,FoldStream.dst_len]
  have hpreEq : pre = SigWindow.dst.take 4896 := by
    rw [← full, List.take_left' size]
  obtain ⟨u,su,up,ur,ud,uz,pad,pref,um⟩ := copy_prefix h hp empty pre0
  obtain ⟨v,uv,vp,vd,vm⟩ := tables_run h up ur ud uz pad
  have together : MemEqOutside [(0xfe05f0,0xffcf70)] s v := by
    intro x hx
    simp at hx
    exact (vm x (by simp [scratch];omega)).trans (um x (by simp [scratch];omega))
  have padOk : v.getMem (W (0xfe05f0+74616)) = 0#64 := by
    refine (vm _ ?_).trans ((um _ ?_).trans (empty _ (by decide) (by decide))) <;>
      simp [scratch,W]
  have descV : DataAt sgFoldDesc 0xfff140 v := by
    apply keep_data desc0 _ (by rw [sgFoldDesc_length]; decide)
    intro x hx _
    exact together x (by simp; omega)
  obtain ⟨f,vf,fp,foldF,fm⟩ := fold_run h vp descV
  have prefV : DataAt pre 0xff2970 v := by
    rw [hpreEq]
    apply keep_data pref _ (by rw [List.length_take,SigWindow.dst_len]; decide)
    intro x hx hi
    rw [List.length_take, SigWindow.dst_len] at hi
    exact vm x (by simp [scratch]; omega)
  have prefF : DataAt pre 0xff2970 f := by
    apply keep_data prefV _ (by rw [size]; decide)
    intro x hx hi
    rw [size] at hi
    exact fm x (by simp; omega)
  have dstF : DataAt (pre ++ FoldStream.dst) 0xff2970 f :=
    joinData prefF foldF (by rw [size]) (by rw [size])
  have vdF : DataAt tables 0xff4a40 f := by
    apply keep_data vd _ (by rw [table_bytes]; decide)
    intro x hx hi
    rw [table_bytes] at hi
    exact fm x (by simp; omega)
  have r := joinData dstF vdF (by rw [len]) (by rw [len])
  have togetherF : MemEqOutside [(0xfe05f0,0xffcf70)] s f := by
    intro x hx
    simp at hx
    exact (fm x (by simp; omega)).trans (together x (by simp; omega))
  have padF : f.getMem (W (0xfe05f0+74616)) = 0#64 :=
    (fm _ (by simp [W])).trans padOk
  have packed : DataAt RankBoot.compact 0xfff520 f := by
    apply keep_data end0 _ (by rw [RankBoot.compact_len];decide)
    intro x hx _
    exact togetherF x (by simp;omega)
  obtain ⟨w,fw,wp,fin,wf⟩ := RankBoot.install h.ranks fp packed
  have wt := symRun_sound handoffBlock h.handoff w wp trivial
  have saved : DataAt (pre ++ FoldStream.dst ++ tables) 0xff2970 w := by
    apply keep_data r _ (by rw [List.length_append,len,table_bytes];decide)
    intro x _ hi
    rw [List.length_append,len,table_bytes] at hi
    exact wf x (by simp;omega)
  have frame : MemEqOutside [(0xfe05f0,0x1000000)] s w := by
    intro x hx
    simp at hx
    exact (wf x (by simp;omega)).trans (togetherF x (by simp;omega))
  have a := joinData saved fin (by rw [List.length_append,len,table_bytes])
    (by rw [List.length_append,len,table_bytes])
  have step : Steps im s synthSteps synthCycles (handoffBlock.res.toState w) :=
    Steps.of_eq ((((su.trans uv).trans vf).trans fw).trans wt)
      (by unfold synthSteps; simp only [handoffBlock.res]; omega)
      (by unfold synthCycles; simp only [handoffBlock.res]; omega)
  exact ⟨_,step,rfl,rfl,(wf _ (by simp [W])).trans padF,a,frame⟩

abbrev setupSteps := NttBoot.bootSteps + synthSteps + LzSg.stageSteps
abbrev setupCycles := NttBoot.bootCycles + synthCycles + LzSg.stageSteps

theorem startup {im : Image} {pre : List Byte} {s : MachineState} (len : im.code.length = 6660)
    (nc : CodeAt im 0x1584 (driver rear)) (hd : CodeAt im 0x156c LzSg.headPad)
    (lc : CodeAt im 0x17a4 LzSg.slotCode)
    (np : pre.length = 4896) (full : pre ++ FoldStream.dst = SigWindow.dst)
    (hp : s.pc = 0x1000) (hr : s.getReg .x2 = W 0xfff140)
    (empty : Blank s) (ld : DataAt LzSg.data 0xfff140 s)
    (hz : ∀ a : Word, 0xff2970 ≤ a.toNat → (a.toNat < 0xfff140 ∨ 0x1000000 ≤ a.toNat) →
      s.getMem a = 0#64) :
    ∃ t steps cost, Steps (program im pre) s steps cost t ∧
      steps ≤ setupSteps ∧ cost ≤ setupCycles ∧
      t.pc = 0x13dc ∧ t.getReg .x2 = W 0xfe05f0 ∧
      DataAt (Ntt.data ++ List.replicate 8 0 ++ (pre ++ FoldStream.dst ++ tables ++ fixedTail)) 0xfe05f0 t ∧
      MemEqOutside [(0xfe05f0,0x1000000)] s t := by
  obtain ⟨hf,h⟩ := program_at (pre:=pre) len
  have hc := code_at (pre:=pre) nc (by decide)
  have hh := code_at (pre:=pre) hd (by decide)
  have ha := code_at (pre:=pre) lc (by decide)
  let u := s.setPC 0x7878
  have dec : decodeInstruction entry = some (.base (.JAL .x0 26744#21)) := rfl
  have su : Steps (program im pre) s 1 1 u :=
    jump ((CodeAt.fetch_at hf 0 entry rfl s hp).trans dec) (by rw [hp];rfl)
  obtain ⟨w,j,uw,hj,wp,we,wd,wde,wc,wm⟩ :=
    activate (s:=u) (CodeAt.sub h.prepare 0 3 (by decide)) hh ha rfl
      (MachineState.getReg_setPC.trans hr)
      (fun q lq uq => MachineState.getMem_setPC.trans (empty q lq uq))
      (fun i hi => MachineState.getMem_setPC.trans (ld i hi))
      (fun a lo hi => MachineState.getMem_setPC.trans (hz a lo hi))
  obtain ⟨v,wv,vp,vr,vz,vd,vm⟩ := restore (s:=w) h wp we wd wde wc np full
  obtain ⟨x,i,c,vx,hi,hc',xp,xr,xd,xm⟩ :=
    install (s:=v) (a:=0xfe05f0) (suffix:=pre ++ FoldStream.dst ++ tables ++ fixedTail) hc jointRear vp vr (by decide)
      (by rw [List.length_append,List.length_append,List.length_append,np,FoldStream.dst_len,table_bytes,tail_len];decide) vz vd
  refine ⟨x,_,_,((su.trans uw).trans wv).trans vx,?_,?_,xp,xr,xd,?_⟩
  · unfold setupSteps synthSteps bootSteps;omega
  · unfold setupCycles synthCycles bootCycles;omega
  · intro q hq
    exact (xm q (by simp at hq ⊢;omega)).trans ((vm q hq).trans ((wm q hq).trans MachineState.getMem_setPC))

end ShrincsGolfCandidate.S2769.Machine.DpBoot
