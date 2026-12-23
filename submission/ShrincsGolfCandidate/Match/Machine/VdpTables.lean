-- Modified 2026-12-22 (Yukon, P6e / Cut 1: A/B/C passes through `row2` + `vSeq` with direct-to-out writes; idea: public notes 43b83921, 14bfdedf)
import ShrincsGolfCandidate.Match.Machine.VdpGroups

namespace ShrincsGolfCandidate.S2769.Machine.Vdp

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open NttBoot Survive WDp
open DpBoot (saved ScanRegs Apart read_away Pad CellRow scratch window runVal pad_write
  segment emit_segment spanBounds segment_length last)

set_option maxRecDepth 8000
set_option maxHeartbeats 1800000

variable {im : Image} {s : MachineState}

def middle : List Byte := (dpBytes 43 2 11).drop 7640

theorem tail_start : middle = chunks 43 9 9 2 := by
  have d : dpBytes 43 2 11 = dpPack 43 9 (widths 43 9 (9 + 2)) := rfl
  have l : (dpPack 43 9 (widths 43 9 9)).length = 7640 := by
    rw [dpPack_length, widths_length]; rfl
  rw [middle, d, chunks_pack, ← l, List.drop_left]

private theorem plain_cyc : 9 + (vSeqCost 43 11 0 10 + 1) + 2 + r2Cost 43 11 10 = 25099 := by rfl
private theorem middle_cyc : 5 + r2Cost 43 9 9 + 2 + r2Cost 43 9 10 = 7818 := by rfl
private theorem broad_cyc : 9 + (vSeqCost 54 10 0 9 + 1) + 2 + r2Cost 54 10 9 + 2 + r2Cost 54 10 10 + 1 = 29481 := by rfl

theorem plain_run (h : Schedule im) (hp : s.pc = 0x2b28)
    (ha : s.getReg .x11 = W (scratch 0)) (hd : s.getReg .x9 = W 0xff4a40)
    (h7 : s.getReg .x7 = 1#64)
    (z : CellRow s 43 11 0) (pad : Pad s) (zall : ∀ m, 1 ≤ m → m ≤ 11 → Zero s m 0) :
    ∃ t, Steps im s 25099 25099 t ∧ t.pc = 0x2b54 ∧ t.getReg .x9 = W 0xff7b28 ∧
      t.getReg .x7 = 1#64 ∧ t.getReg .x21 = W (scratch 0) ∧ Pad t ∧
      (∀ j ≤ 11, CellRow t 43 11 j) ∧ DataAt (dpBytes 43 0 11) 0xff4a40 t ∧
      Work 0xff4a40 0xffcf70 s t := by
  have su := symRun_sound seedABlock h.seedA s hp (by
    simp only [seedABlock.res, Result.obligs, Oblig.all, Oblig.holds, Addr.eval, E.eval, hd, BitVec.add_zero]; decide)
  let u := seedABlock.res.toState s
  have um : MemEqOutside [(0xff4a40, 0xff4a48)] s u := by
    intro a ha'
    simp only [List.forall_mem_singleton] at ha'
    simp only [u, Result.toState_getMem, seedABlock.res, memEval, Addr.eval, E.eval, hd, BitVec.add_zero]
    rw [if_neg (by intro e; rw [e] at ha'; exact (by decide : ¬((W 0xff4a40).toNat < 0xff4a40 ∨ 0xff4a48 ≤ (W 0xff4a40).toNat)) ha')]
  have u0 : u.getMem (W 0xff4a40) = 1#64 := by
    simp only [u, Result.toState_getMem, seedABlock.res, memEval, Addr.eval, E.eval, hd, BitVec.add_zero, ↓reduceIte, h7]
  have u_row : CellRow u 43 11 0 := fun i hi => (um _ (by simp [scratch]; omega)).trans (z i hi)
  have u_pad : Pad u := fun j hj l hl1 hl2 => (um _ (by simp [scratch]; omega)).trans (pad j hj l hl1 hl2)
  have u_zs : ∀ j < 11, Zero u (j + 1) (2 * r2Pairs 43 11 j) := fun j hj i _ hi =>
    (um _ (by simp [scratch]; omega)).trans (zall (j + 1) (by omega) (by omega) i (Nat.zero_le _) hi)
  obtain ⟨v, sv, vp, v11, v20, v7, v21, v26, grp⟩ :=
    vSeq_run h.engine h.vSeq 10 (s := u) (w := 43) (p := 11) (lo := 0) (d := 0xff4a48) (v := 21) (c := 42) (L := 232) (wd := 43)
      (by decide) loopA_spans rfl ha (by change s.getReg .x9 + 8#64 = _; rw [hd]; rfl) rfl rfl rfl rfl rfl u_row u_pad
      (fun j hj => by simpa using u_zs j (by omega))
      (by decide) (by decide) (by decide) (fun k hk => by interval_cases k <;> decide) (by decide) (by decide) (fun j hj => by simpa using plain_bounds j (by omega)) (by decide) (by decide) (by decide)
  have vp' : v.pc = 0x2b4c := by rw [vp]; change (0x2b4c#64 : Word) &&& ~~~1#64 = _; decide
  have sl := symRun_sound lastABlock h.lastA v vp' trivial
  let v1 := lastABlock.res.toState v
  have v1m : ∀ x, v1.getMem x = v.getMem x := fun _ => rfl
  have z10 : Zero v1 11 (2 * r2Pairs 43 11 10) :=
    r2_zero_keep (u_zs 10 (by decide)) grp.2.2.2.2 (by decide) (by decide) (by decide)
  have hd10 := plain_bounds 10 (by decide)
  have hd10_eq : 0xff4a48 + (chunks 43 11 0 10).length = 0xff6eb0 := by rw [chunks_len_eq]; rfl
  rw [hd10_eq] at hd10
  obtain ⟨t, st, tp, _, t9, tr, tc, tz, td, tm⟩ :=
    r2_one_step h.engine (s := v1) (w := 43) (p := 11) (k := 10) rfl v11 (show v1.getReg .x9 = W 0xff6eb0 by change v.getReg .x9 = _; rw [grp.1, hd10_eq]) rfl v20
      (grp.2.1 10 (by decide) (by decide)) grp.2.2.1 z10 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) hd10
  have tp' : t.pc = 0x2b54 := by rw [tp]; change (0x2b54#64 : Word) &&& ~~~1#64 = _; decide
  have grp' := r2_join_one grp (by rw [hd10_eq]; exact t9) tc tz (by rw [hd10_eq]; exact td) (by rw [hd10_eq]; exact tm)
    (by decide) (by decide) (by decide) (by rw [plain_length]; decide)
  have w_all : Work 0xff4a40 0xffcf70 s t := fun x hx => by
    simp only [List.forall_mem_cons] at hx
    exact (grp'.2.2.2.2 x (by simp only [List.forall_mem_cons]; exact ⟨hx.1, hx.2.1.imp_left (by omega), by simp⟩)).trans
      (um x (by simp only [List.forall_mem_singleton]; exact hx.2.1.imp_right (by omega)))
  have seg0 : DataAt (segment 43 11 0) 0xff4a40 t :=
    seed_write t (by decide) (by decide) (by decide) (by decide)
      ((grp'.2.2.2.2 (W 0xff4a40) (by simp [scratch])).trans u0)
  have d_all : DataAt (dpBytes 43 0 11) 0xff4a40 t := by
    rw [show dpBytes 43 0 11 = dpPack 43 11 (widths 43 11 11) from rfl, block0]
    exact joinData seg0 grp'.2.2.2.1 (by rw [segment_length (by decide), wp_zero])
      (by rw [segment_length (by decide), wp_zero])
  have t7 : t.getReg .x7 = 1#64 := (tr .x7 (by decide)).trans (v7.trans h7)
  have t21 : t.getReg .x21 = W (scratch 0) := (tr .x21 (by decide)).trans (v21.trans ha)
  -- Check exact register preservation of x7 and x21 across vSeq!
  have e_t9 : t.getReg .x9 = W 0xff7b28 := by rw [grp'.1, plain_length]
  refine ⟨t, Steps.of_eq (((su.trans sv).trans sl).trans st) plain_cyc plain_cyc, tp', e_t9,
    ?_, ?_, grp'.2.2.1, fun j hj => grp'.2.1 j (by omega) hj, d_all, w_all⟩
  · -- x7 preserved across r2_one_step, lastABlock, vSeq, seedABlock!
    exact t7
  · exact t21

theorem middle_run (h : Schedule im) (hp : s.pc = 0x2b54)
    (hd : s.getReg .x9 = W 0xff7b28) (ra : ∀ j ≤ 11, CellRow s 43 11 j) (pad : Pad s) :
    ∃ t, Steps im s 7818 7818 t ∧ t.pc = 0x2b70 ∧ t.getReg .x9 = W 0xff8e30 ∧
      t.getReg .x7 = s.getReg .x7 ∧ t.getReg .x21 = s.getReg .x21 ∧ Pad t ∧
      DataAt middle 0xff7b28 t ∧ Work 0xff7b28 0xffcf70 s t ∧
      (∀ j ≤ 9, CellRow t 43 11 j) := by
  have su := symRun_sound tailBHead (CodeAt.sub h.tailB 0 5 (by decide)) s hp trivial
  let u := tailBHead.res.toState s
  have z9 : Zero u 10 (2 * r2Pairs 43 9 9) :=
    (zero_of_row (ra 10 (by decide)) (by decide) (by decide))
  obtain ⟨v, sv, vp, v11, v9, vr, vc, vz, vd, vm⟩ :=
    r2_one_step h.engine (s := u) (w := 43) (p := 9) (k := 9) rfl rfl hd rfl rfl (ra 9 (by decide)) pad z9
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have vp' : v.pc = 0x2b68 := by rw [vp]; change (0x2b68#64 : Word) &&& ~~~1#64 = _; decide
  have sl := symRun_sound tailBTail (CodeAt.sub h.tailB 5 2 (by decide)) v vp' trivial
  let v1 := tailBTail.res.toState v
  have z10 : Zero v1 11 (2 * r2Pairs 43 9 10) := zero_top (by decide)
  have v9_eq : v.getReg .x9 = W 0xff81b8 := by rw [v9]; rfl
  obtain ⟨t, st, tp, _, t9, tr, tc, tz, td, tm⟩ :=
    r2_one_step h.engine (s := v1) (w := 43) (p := 9) (k := 10) rfl v11 v9_eq rfl (vr .x20 (by decide)) vc vz z10
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have tp' : t.pc = 0x2b70 := by rw [tp]; change (0x2b70#64 : Word) &&& ~~~1#64 = _; decide
  have g1 : RowGrp 43 9 9 1 0xff7b28 s v :=
    ⟨by rw [v9]; rfl, fun j hj hj' => by
      by_cases e : j = 10
      · rwa [e]
      · rw [show j = 9 by omega]; exact r2_row_keep (ra 9 (by decide)) vm (by decide) (by decide) (by decide),
     vz, by rw [chunks, chunks, List.nil_append]; exact vd,
     fun x hx => vm x (by simp only [List.forall_mem_cons] at hx ⊢; exact ⟨hx.1, hx.2.1, by simp⟩)⟩
  have g2 := r2_join_one g1 (by rw [show (chunks 43 9 9 1).length = 8 * dpSpan 43 9 10 by rw [chunks_len_eq]; rfl]; exact t9)
    tc tz (by rw [show (chunks 43 9 9 1).length = 8 * dpSpan 43 9 10 by rw [chunks_len_eq]; rfl]; exact td)
    (by rw [show (chunks 43 9 9 1).length = 8 * dpSpan 43 9 10 by rw [chunks_len_eq]; rfl]; exact tm)
    (by decide) (by decide) (by decide) (by rw [tailB_length]; decide)
  rw [tail_start]
  have w_all : Work 0xff7b28 0xffcf70 s t := fun x hx =>
    g2.2.2.2.2 x (by simp only [List.forall_mem_cons] at hx ⊢; exact ⟨hx.1.imp_left (by unfold scratch; omega), hx.2.1, by simp⟩)
  exact ⟨t, Steps.of_eq (((su.trans sv).trans sl).trans st) middle_cyc middle_cyc, tp',
    by rw [g2.1, tailB_length], (tr .x7 (by decide)).trans (vr .x7 (by decide)),
    (tr .x21 (by decide)).trans (vr .x21 (by decide)), g2.2.2.1, g2.2.2.2.1, w_all,
    fun j hj => r2_row_keep (ra j (by omega)) g2.2.2.2.2 (by omega) (by decide) (by decide)⟩

theorem broad_run (h : Schedule im) (hp : s.pc = 0x2b70) (hd : s.getReg .x9 = W 0xff8e30)
    (h7 : s.getReg .x7 = 1#64) (h21 : s.getReg .x21 = W (scratch 0))
    (z : CellRow s 54 10 0) (pad : Pad s) (zz : ∀ j < 11, Zero s (j + 1) (2 * r2Pairs 54 10 j)) :
    ∃ t, Steps im s 29481 29481 t ∧ t.pc = 0x2bc0 ∧ t.getReg .x9 = W 0xffcf70 ∧
      DataAt (dpBytes 54 1 11) 0xff8e30 t ∧ Work 0xff8e30 0xffcf70 s t := by
  have su := symRun_sound seedCBlock h.seedC s hp (by
    simp only [seedCBlock.res, Result.obligs, Oblig.all, Oblig.holds, Addr.eval, E.eval, hd, BitVec.add_zero]; decide)
  let u := seedCBlock.res.toState s
  have um : MemEqOutside [(0xff8e30, 0xff8e38)] s u := by
    intro a ha'
    simp only [List.forall_mem_singleton] at ha'
    simp only [u, Result.toState_getMem, seedCBlock.res, memEval, Addr.eval, E.eval, hd, BitVec.add_zero]
    rw [if_neg (by intro e; rw [e] at ha'; exact (by decide : ¬((W 0xff8e30).toNat < 0xff8e30 ∨ 0xff8e38 ≤ (W 0xff8e30).toNat)) ha')]
  have u0 : u.getMem (W 0xff8e30) = 1#64 := by
    simp only [u, Result.toState_getMem, seedCBlock.res, memEval, Addr.eval, E.eval, hd, BitVec.add_zero, ↓reduceIte, h7]
  have u_row : CellRow u 54 10 0 := fun i hi => (um _ (by simp [scratch]; omega)).trans (z i hi)
  have u_pad : Pad u := fun j hj l hl1 hl2 => (um _ (by simp [scratch]; omega)).trans (pad j hj l hl1 hl2)
  have u_zs : ∀ j < 11, Zero u (j + 1) (2 * r2Pairs 54 10 j) := fun j hj i h1 h2 =>
    (um _ (by simp [scratch]; omega)).trans (zz j hj i h1 h2)
  obtain ⟨v, sv, vp, v11, v20, _, _, _, grp⟩ :=
    vSeq_run h.engine h.vSeq 9 (s := u) (w := 54) (p := 10) (lo := 0) (d := 0xff8e38) (v := 27) (c := 53) (L := 266) (wd := 54)
      (by decide) loopC_spans rfl h21 (by change s.getReg .x9 + 8#64 = _; rw [hd]; rfl) rfl rfl rfl rfl rfl u_row u_pad
      (fun j hj => by simpa using u_zs j (by omega))
      (by decide) (by decide) (by decide) (fun k hk => by interval_cases k <;> decide) (by decide) (by decide) (fun j hj => by simpa using broad_bounds j (by omega)) (by decide) (by decide) (by decide)
  have vp' : v.pc = 0x2b94 := by rw [vp]; change (0x2b94#64 : Word) &&& ~~~1#64 = _; decide
  have sl1 := symRun_sound lastC1Block (CodeAt.sub h.lastC 0 2 (by decide)) v vp' trivial
  let v1 := lastC1Block.res.toState v
  have z9 : Zero v1 10 (2 * r2Pairs 54 10 9) :=
    r2_zero_keep (u_zs 9 (by decide)) grp.2.2.2.2 (by decide) (by decide) (by decide)
  have hd9_eq : 0xff8e38 + (chunks 54 10 0 9).length = 0xffb3b0 := by rw [chunks_len_eq]; rfl
  obtain ⟨v2, s2, p2, v2_11, v2_9, tr2, tc2, tz2, td2, tm2⟩ :=
    r2_one_step h.engine (s := v1) (w := 54) (p := 10) (k := 9) rfl v11 (show v1.getReg .x9 = W 0xffb3b0 by change v.getReg .x9 = _; rw [grp.1, hd9_eq]) rfl v20
      (grp.2.1 9 (by decide) (by decide)) grp.2.2.1 z9 (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)
  have g1 := r2_join_one grp (by rw [hd9_eq]; exact v2_9) tc2 tz2 (by rw [hd9_eq]; exact td2) (by rw [hd9_eq]; exact tm2)
    (by decide) (by decide) (by decide) (by rw [chunks_len_eq]; decide)
  have p2' : v2.pc = 0x2b9c := by rw [p2]; change (0x2b9c#64 : Word) &&& ~~~1#64 = _; decide
  have sl2 := symRun_sound lastC2Block (CodeAt.sub h.lastC 2 2 (by decide)) v2 p2' trivial
  let v2' := lastC2Block.res.toState v2
  have z10 : Zero v2' 11 (2 * r2Pairs 54 10 10) := zero_top (by decide)
  have hd10_eq : 0xff8e38 + (chunks 54 10 0 10).length = 0xffc190 := by rw [chunks_len_eq]; rfl
  obtain ⟨v3, s3, p3, _, v3_9, _, tc3, tz3, td3, tm3⟩ :=
    r2_one_step h.engine (s := v2') (w := 54) (p := 10) (k := 10) rfl v2_11 (show v2'.getReg .x9 = W 0xffc190 by change v2.getReg .x9 = _; rw [g1.1, hd10_eq]) (tr2 .x10 (by decide)) rfl
      tc2 tz2 z10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have g2 := r2_join_one g1 (by rw [hd10_eq]; exact v3_9) tc3 tz3 (by rw [hd10_eq]; exact td3) (by rw [hd10_eq]; exact tm3)
    (by decide) (by decide) (by decide) (by rw [broad_length])
  have p3' : v3.pc = 0x2ba4 := by rw [p3]; change (0x2ba4#64 : Word) &&& ~~~1#64 = _; decide
  have sj := symRun_sound lastCJmpBlock (CodeAt.sub h.lastC 4 1 (by decide)) v3 p3' trivial
  let t := lastCJmpBlock.res.toState v3
  have w_all : Work 0xff8e30 0xffcf70 s t := fun x hx => by
    simp only [List.forall_mem_cons] at hx
    exact (g2.2.2.2.2 x (by simp only [List.forall_mem_cons]; exact ⟨hx.1, hx.2.1.imp_left (by omega), by simp⟩)).trans
      (um x (by simp only [List.forall_mem_singleton]; exact hx.2.1.imp_right (by omega)))
  have seg0 : DataAt (segment 54 10 0) 0xff8e30 t :=
    seed_write t (by decide) (by decide) (by decide) (by decide)
      ((g2.2.2.2.2 (W 0xff8e30) (by simp [scratch])).trans u0)
  have d_all : DataAt (dpBytes 54 1 11) 0xff8e30 t := by
    rw [show dpBytes 54 1 11 = dpPack 54 10 (widths 54 10 11) from rfl, block0]
    exact joinData seg0 g2.2.2.2.1 (by rw [segment_length (by decide), wp_zero])
      (by rw [segment_length (by decide), wp_zero])
  exact ⟨t, Steps.of_eq ((((((su.trans sv).trans sl1).trans s2).trans sl2).trans s3).trans sj) broad_cyc broad_cyc,
    rfl, by change v3.getReg .x9 = _; rw [g2.1, broad_length], d_all, w_all⟩

end ShrincsGolfCandidate.S2769.Machine.Vdp
