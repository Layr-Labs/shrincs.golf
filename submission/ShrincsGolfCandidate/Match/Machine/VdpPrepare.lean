-- Modified 2026-12-17 (Yukon, pad chain on PR 993): the verifier code behind the path core moved down by 50 words; addresses and jump words follow.
-- Modified 2026-12-17 (Yukon, path links on PR 993): the verifier code behind the path routes moved down by 164 words; addresses and jump words follow.
-- PiHiker 2026-12-16. Share verifier chain setup just before the two walk loops.
-- Modified 2026-12-16 by PiHiker. Store the rank runs as keys to a two-byte dictionary.
-- Modified 2026-12-16 by PiHiker. Decode the shared fold dictionary in memory.
-- Modified 2026-12-16 by PiHiker. Decode the shared fold dictionary in memory.
-- Modified 2026-12-16 by PiHiker. Verifier packing after Sikloon-btc PR 980 (f26e9c78aa8), on hashsmasher420 PR 979. Repack the reflected decoder and three helpers.
-- Modified 2026-12-16 by PiHiker. Share the verifier's two WOTS loop bodies with an x1 return link.
-- Modified 2026-12-16 by PiHiker. Initialize scratch and reconstruct the 3504-byte fold prefix.
import ShrincsGolfCandidate.Match.Machine.VdpSchedule
import ShrincsGolfCandidate.Match.Machine.FoldImg

namespace ShrincsGolfCandidate.S2769.Machine.Vdp

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open NttBoot Survive WDp
open DpBoot (saved ScanRegs Apart read_away Pad CellRow scratch window runVal pad_write
  segment emit_segment spanBounds segment_length last)

set_option maxRecDepth 8000
set_option maxHeartbeats 1800000



variable {im : Image} {s t : MachineState}

def Blank (s : MachineState) :=
  ∀ q, 0xfe05f0 ≤ q → q < 0xff3c90 → s.getMem (W q) = 0#64

private theorem vfFoldDesc_odd : ∀ i < 9,
    (extractHalfword (bytesToWordLE ((vfFoldDesc.drop (8 * (i / 4))).take 8)) (i % 4)).toNat =
      FoldGen.descOdd.getD i 0 := by
  decide

private theorem vfFoldDesc_even : ∀ i < 9,
    (extractHalfword (bytesToWordLE ((vfFoldDesc.drop (8 * ((9 + i) / 4))).take 8)) ((9 + i) % 4)).toNat =
      FoldGen.descEven.getD i 0 := by
  decide

private theorem fold_dst_parts :
    FoldStream.dst = paddedFoldTable (Fold91.row91 1) ++ paddedFoldTable (Fold91.row91 0) := by
  have h1 := foldTable_link 1
  have h0 := foldTable_link 0
  have e1 : (dataSections.getD 0 (0, [])).2 = paddedFoldTable (Fold91.row91 1) := congrArg Prod.snd h1
  have e0 : (dataSections.getD 1 (0, [])).2 = paddedFoldTable (Fold91.row91 0) := congrArg Prod.snd h0
  have hd : dataSections.take 2 = [dataSections.getD 0 (0, []), dataSections.getD 1 (0, [])] := rfl
  rw [FoldStream.dst, hd]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, e1, e0]

def Work (d e : Nat) (s t : MachineState) :=
  MemEqOutside [(scratch 1,scratch 11+3552),(d,e)] s t

theorem copy_prefix (h : Schedule im) (hp : s.pc = 0x30cc)
    (r : s.getReg .x2 = W 0xfff4f0) (empty : Blank s)
    (ld : DataAt vfFoldDesc 0xfff4f0 s) :
    ∃ t, Steps im s 12174 17304 t ∧ t.pc = 0x310c ∧ t.getReg .x11 = W (scratch 0) ∧
      t.getReg .x9 = W 0xff4a40 ∧ (∀ w p, CellRow t w p 0) ∧
      Pad t ∧ (∀ k, 1 ≤ k → k ≤ 11 → ∀ i < 444, t.getMem (W (scratch k + 8*i)) = 0#64) ∧
      DataAt FoldStream.dst 0xff3c90 t ∧
      MemEqOutside [(scratch 0,scratch 0+8),(0xff3c90,0xff4a40)] s t := by
  have hcA : CodeAt im 0x30cc prepACode := CodeAt.sub h.prepare 0 10 (by decide)
  have hcB : CodeAt im 0x30f8 prepBCode := CodeAt.sub h.prepare 11 2 (by decide)
  have hcC : CodeAt im 0x3108 prepCCode := CodeAt.sub h.prepare 15 1 (by decide)
  -- 1. prepACode (10 steps)
  have st1 := symRun_sound prepABlock hcA s hp (by simp only [prepABlock.res,Result.obligs,Oblig.all])
  let u1 := prepABlock.res.toState s
  have u1_mem : MemEqOutside [(scratch 0,scratch 0+8)] s u1 := by
    change MemEqOutside _ s (prepABlock.res.st.toState s (prepABlock.res.pc.eval s))
    apply SymState.memEqOutside
    intro kv hk b hb
    simp only [prepABlock.res,List.mem_cons,List.not_mem_nil,or_false] at hk
    subst kv
    have out := hb _ (List.mem_cons_self ..)
    rintro rfl
    exact (by decide : ¬((W (scratch 0)).toNat < scratch 0 ∨
      scratch 0+8 ≤ (W (scratch 0)).toNat)) out
  have u1_sc0 : u1.getMem (W (scratch 0)) = 1#64 := by
    rw [show u1 = prepABlock.res.st.toState s (prepABlock.res.pc.eval s) from rfl, SymState.toState_getMem]
    rfl
  -- 2. jal x1, tabCode (odd)
  have hf1 : fetch im u1 = some (.base (.JAL .x1 668#21)) :=
    (CodeAt.fetch_at h.prepare 10 0x29c000ef#32 rfl u1 rfl).trans rfl
  have st2 := FoldGen.BootNtt.Steps.of_jal_reg hf1
  let u2 := (u1.setReg .x1 (u1.pc + 4#64)).setPC (u1.pc + signExtend21 668#21)
  have u2_mem : ∀ a, u2.getMem a = u1.getMem a := fun _ => rfl
  have u2_odd : ∀ i < 9, (u2.getHalfword (W (0xfff4f0 + 2 * i))).toNat = FoldGen.descOdd.getD i 0 := by
    intro i hi
    have hD : DataAt vfFoldDesc 0xfff4f0 u2 := by
      apply DpBoot.keep_data ld _ (by rw [vfFoldDesc_length]; decide)
      intro x hx _
      exact (u2_mem x).trans (u1_mem x (by simp [scratch]; omega))
    rw [FoldGen.half_of_dataAt hD (by decide) (by rw [vfFoldDesc_length]; decide) i
        (by rw [vfFoldDesc_length]; omega)]
    exact vfFoldDesc_odd i hi
  -- 3. tab_run odd (7, 43) -> [0xff3c90, 0xff42a0)
  obtain ⟨u3, st3, u3_pc, hw3, u3_x10, u3_x2, u3_pres⟩ :=
    FoldGen.tab_run h.tab (m := 7) (w := 43) (base := 0xff3c90) (dp := 0xfff4f0) (ds := FoldGen.descOdd)
      (by decide) (by decide) (by decide) rfl (by decide) (by decide) (by decide) (by decide) (by decide)
      u2 rfl r rfl rfl rfl rfl rfl u2_odd
  have u2_ra : u2.getReg .x1 = 0x30f8#64 := by
    simp only [u2, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide : Reg.x1 ≠ Reg.x0)]
    rfl
  have u3_pc' : u3.pc = 0x30f8#64 := by rw [u3_pc, u2_ra]; rfl
  -- 4. prepBCode (2 steps)
  have st4 := symRun_sound prepBBlock hcB u3 u3_pc' trivial
  let u4 := prepBBlock.res.toState u3
  have u4_mem : ∀ a, u4.getMem a = u3.getMem a := SymState.memEq_of_nil rfl u3 _
  -- 5. jal x1, tabCode (even)
  have hf2 : fetch im u4 = some (.base (.JAL .x1 656#21)) :=
    (CodeAt.fetch_at h.prepare 13 0x290000ef#32 rfl u4 rfl).trans rfl
  have st5 := FoldGen.BootNtt.Steps.of_jal_reg hf2
  let u5 := (u4.setReg .x1 (u4.pc + 4#64)).setPC (u4.pc + signExtend21 656#21)
  have u5_mem : ∀ a, u5.getMem a = u3.getMem a := fun a => u4_mem a
  have u5_even : ∀ i < 9, (u5.getHalfword (W (0xfff502 + 2 * i))).toNat = FoldGen.descEven.getD i 0 := by
    intro i hi
    have hD : DataAt vfFoldDesc 0xfff4f0 u5 := by
      apply DpBoot.keep_data ld _ (by rw [vfFoldDesc_length]; decide)
      intro x hx _
      have hk : u3.getMem x = u2.getMem x :=
        hw3.keys x (Or.inr (by
          rw [FoldGen.tabCells_length _ _ _ (by decide), show FoldGen.descOdd.length = 9 from rfl]
          omega))
      exact (u5_mem x).trans (hk.trans ((u2_mem x).trans (u1_mem x (by simp [scratch]; omega))))
    have heq : 0xfff502 + 2 * i = 0xfff4f0 + 2 * (9 + i) := by omega
    rw [heq, FoldGen.half_of_dataAt hD (by decide) (by rw [vfFoldDesc_length]; decide) (9 + i)
        (by rw [vfFoldDesc_length]; omega)]
    exact vfFoldDesc_even i hi
  -- 6. tab_run even (6, 54) -> [0xff42a0, 0xff4a3c)
  obtain ⟨u6, st6, u6_pc, hw6, u6_x10, -, u6_pres⟩ :=
    FoldGen.tab_run h.tab (m := 6) (w := 54) (base := 0xff42a0) (dp := 0xfff502) (ds := FoldGen.descEven)
      (by decide) (by decide) (by decide) rfl (by decide) (by decide) (by decide) (by decide) (by decide)
      u5 rfl u3_x2 u3_x10 rfl rfl
      (u3_pres .x30 (by decide)) (u3_pres .x31 (by decide)) u5_even
  have u5_ra : u5.getReg .x1 = 0x3104#64 := by
    simp only [u5, MachineState.getReg_setPC, MachineState.getReg_setReg_eq (by decide : Reg.x1 ≠ Reg.x0)]
    rfl
  have u6_pc' : u6.pc = 0x3104#64 := by rw [u6_pc, u5_ra]; rfl
  -- 7. sw x0, 0(x10) at 0xff4a3c
  have hf3 : fetch im u6 = some (.base (.SW .x10 .x0 0#12)) :=
    (CodeAt.fetch_at h.prepare 14 0x00052023#32 rfl u6 u6_pc').trans rfl
  have st7 := FoldGen.step_sw hf3 (p := 0xff4a3c) (v := 0)
    (by rw [u6_x10]; exact BitVec.add_zero _) rfl (by decide) (by decide)
  let u7 := (u6.setWord32 (BitVec.ofNat 64 0xff4a3c) (BitVec.ofNat 32 0)).setPC (u6.pc + 4)
  have u7_pc : u7.pc = 0x3108#64 := by show u6.pc + 4 = _; rw [u6_pc']; rfl
  have hw7 : FoldGen.Wrote u6 u7 0xff4a3c [0] :=
    (FoldGen.Wrote.one u6 (by decide) (by decide) (by decide)).congr (fun _ => MachineState.getMem_setPC)
  -- 8. addi x9, x10, 4
  have st8 := symRun_sound prepCBlock hcC u7 u7_pc trivial
  let t := prepCBlock.res.toState u7
  have t_mem : ∀ a, t.getMem a = u7.getMem a := SymState.memEq_of_nil rfl u7 _
  -- Combine memory frames: u2 -> u3 -> u5 -> u6 -> u7 -> t only touches [0xff3c90, 0xff4a40)
  have hw_even : FoldGen.Wrote u5 u7 0xff42a0 (FoldGen.tabCells 6 54 FoldGen.descEven ++ [0]) := by
    have hlen : (FoldGen.tabCells 6 54 FoldGen.descEven).length = 487 := by
      rw [FoldGen.tabCells_length _ _ _ (by decide)]; rfl
    exact hw6.append (by rw [hlen]; exact hw7) (by decide) (by rw [hlen]; decide)
  have hw_all : FoldGen.Wrote u2 t 0xff3c90
      (FoldGen.tabCells 7 43 FoldGen.descOdd ++ (FoldGen.tabCells 6 54 FoldGen.descEven ++ [0])) := by
    have hlen1 : (FoldGen.tabCells 7 43 FoldGen.descOdd).length = 388 := by
      rw [FoldGen.tabCells_length _ _ _ (by decide)]; rfl
    have hlen2 : (FoldGen.tabCells 6 54 FoldGen.descEven ++ [0]).length = 488 := by
      rw [List.length_append, FoldGen.tabCells_length _ _ _ (by decide)]; rfl
    have hw_ev' : FoldGen.Wrote u3 u7 0xff42a0 (FoldGen.tabCells 6 54 FoldGen.descEven ++ [0]) :=
      ⟨hw_even.cells,
       fun a ha hz ho => (hw_even.out a ha hz ho).trans (FoldGen.w32_congr u5_mem a),
       fun k hk => (hw_even.keys k hk).trans (u5_mem k)⟩
    exact (hw3.append (by rw [hlen1]; exact hw_ev') (by decide) (by rw [hlen1, hlen2]; decide)).congr t_mem
  have tm : MemEqOutside [(0xff3c90, 0xff4a40)] u1 t := by
    intro a ha
    have ha' := ha (0xff3c90, 0xff4a40) (by simp)
    have hlen : (FoldGen.tabCells 7 43 FoldGen.descOdd ++ (FoldGen.tabCells 6 54 FoldGen.descEven ++ [0])).length = 876 := by
      rw [List.length_append, List.length_append, FoldGen.tabCells_length _ _ _ (by decide),
          FoldGen.tabCells_length _ _ _ (by decide)]; rfl
    exact (hw_all.keys a (by rw [hlen]; omega)).trans (u2_mem a)
  have t_odd : DataAt (paddedFoldTable (Fold91.row91 1)) 0xff3c90 t := by
    rw [← FoldGen.tabWords_odd1]
    apply FoldGen.dataAt_of_cells _ (by decide) (by rw [FoldGen.tabCells_length _ _ _ (by decide)]; decide)
    intro g hg
    have hg' : g < (FoldGen.tabCells 7 43 FoldGen.descOdd).length := hg
    have h1 := hw_all.cells g (by rw [List.length_append]; omega)
    rwa [List.getD_append _ _ _ _ hg'] at h1
  have t_even : DataAt (paddedFoldTable (Fold91.row91 0)) 0xff42a0 t := by
    rw [← FoldGen.tabWords_even]
    apply FoldGen.dataAt_of_cells _ (by decide)
      (by rw [List.length_append, FoldGen.tabCells_length _ _ _ (by decide)]; decide)
    intro g hg
    exact (FoldGen.w32_congr t_mem _).trans (hw_even.cells g hg)
  have t_dst : DataAt FoldStream.dst 0xff3c90 t := by
    rw [fold_dst_parts]
    have hl : (paddedFoldTable (Fold91.row91 1)).length = 1552 := by
      have h1 := congrArg Prod.snd (foldTable_link 1)
      have : (dataSections.getD 0 (0, [])).2.length = 1552 := by
        have h2 := dataSections_layout
        cases hds : dataSections with
        | nil => rw [hds] at h2; cases h2
        | cons a as =>
          rw [hds] at h2
          exact congrArg Prod.snd (List.cons.inj h2).1
      exact (congrArg List.length h1).symm.trans this
    exact joinData t_odd t_even (by rw [hl]) (by rw [hl])
  have zero : ∀ q, 0xfe05f0 ≤ q → q < 0xff3c90 →
      (q < scratch 0 ∨ scratch 0+8 ≤ q) → t.getMem (W q) = 0#64 := by
    intro q l v e
    rw [read_away tm (by unfold MEMORY_BYTES;omega) (.inl v),
        read_away u1_mem (by unfold MEMORY_BYTES;omega) e,empty q l v]
  have steps_all := ((((((st1.trans st2).trans st3).trans st4).trans st5).trans st6).trans st7).trans st8
  refine ⟨t, Steps.of_eq steps_all (by unfold FoldGen.tabSteps; rfl) (by unfold FoldGen.tabCycles; rfl),
    rfl, ?_, ?_, ?_, ?_, ?_, t_dst, ?_⟩
  · change u7.getReg .x11 = _
    change u6.getReg .x11 = _
    rw [u6_pres .x11 (by decide)]
    exact u3_pres .x11 (by decide)
  · change u7.getReg .x10 + 4#64 = _
    change u6.getReg .x10 + 4#64 = _
    rw [u6_x10]; rfl
  · intro w p
    change CellRow t w p 0
    intro i hi
    rw [WDp.count,Nat.zero_sub]
    cases i with
    | zero => exact (read_away tm (by decide) (by decide)).trans u1_sc0
    | succ i =>
      rw [zero _ (by unfold scratch;omega) (by unfold scratch;omega) (.inr (by omega))]
      rfl
  · intro k hk j hj l
    exact zero _ (by unfold scratch;omega) (by unfold scratch;omega) (by unfold scratch;omega)
  · intro k hk1 hk2 i hi
    exact zero _ (by unfold scratch;omega) (by unfold scratch;omega) (.inr (by unfold scratch;omega))
  · intro x hx
    simp only [List.forall_mem_cons] at hx
    exact (tm x (by simpa using hx.2.1)).trans (u1_mem x (by simpa using hx.1))


end ShrincsGolfCandidate.S2769.Machine.Vdp
