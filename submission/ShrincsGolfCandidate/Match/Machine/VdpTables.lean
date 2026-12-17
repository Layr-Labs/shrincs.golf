-- Modified 2026-12-17 (Yukon, pad chain on PR 993): the verifier code behind the path core moved down by 50 words; addresses and jump words follow.
-- Modified 2026-12-17 (Yukon, path links on PR 993): the verifier code behind the path routes moved down by 164 words; addresses and jump words follow.
-- PiHiker 2026-12-16. Share verifier chain setup just before the two walk loops.
-- Modified 2026-12-16 by PiHiker. Batch row copies in groups of four.
-- Modified 2026-12-16 by PiHiker. Verifier packing after Sikloon-btc PR 980 (f26e9c78aa8), on hashsmasher420 PR 979. Repack the reflected decoder and three helpers.
-- Modified 2026-12-16 by PiHiker. Share the verifier's two WOTS loop bodies with an x1 return link.
-- Modified 2026-12-16 by PiHiker. Build the three verifier row groups.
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
  have d : dpBytes 43 2 11 = dpPack 43 9 (widths 43 9 (9+2)) := rfl
  have l : (dpPack 43 9 (widths 43 9 9)).length = 7640 := by
    rw [dpPack_length,widths_length]
    rfl
  rw [middle,d,chunks_pack,← l,List.drop_left]

theorem plain_run (h : Schedule im) (hp : s.pc = 0x3170)
    (ha : s.getReg .x11 = W (scratch 0)) (hd : s.getReg .x9 = W 0xff4a40)
    (z : CellRow s 43 11 0) (pad : Pad s) (tc : TailClean s 0) :
    ∃ t, Steps im s 22579 22579 t ∧ t.pc = 0x31a0 ∧ t.getReg .x9 = W 0xff7b28 ∧ Pad t ∧
      TailClean t 0 ∧ CellRow t 43 9 9 ∧ DataAt (dpBytes 43 0 11) 0xff4a40 t ∧
      Work 0xff4a40 0xff7b28 s t := by
  have su := symRun_sound seedABlock h.seedA s hp trivial
  obtain ⟨v, uv, vp, vr, vq, _, _, vd, vm⟩ := emit (s := seedABlock.res.toState s)
    h.engine rfl ha hd (by rw [wp_zero]; rfl) z (by decide) (by decide) (by decide) (by decide)
    (by rw [wp_zero]; decide)
  rw [wp_zero] at uv vq vm
  have vp' : v.pc = 0x3178 := by rw [vp]; change (0x3178#64 &&& ~~~1#64) = 0x3178#64; rfl
  have hinit := symRun_sound plainInitBlock h.plainInit v vp' trivial
  let v1 := plainInitBlock.res.toState v
  have v1_mem : ∀ a, v1.getMem a = v.getMem a := fun _ => rfl
  have v1_row : CellRow v1 43 11 0 := fun i hi => by
    rw [v1_mem, read_away vm (by unfold MEMORY_BYTES scratch; omega) (.inl (by unfold scratch; omega))]
    exact z i hi
  have v1_pad : Pad v1 := fun k hk j hj l => by
    rw [v1_mem, read_away vm (by unfold MEMORY_BYTES scratch; omega) (.inl (by unfold scratch; omega))]
    exact pad k hk j hj l
  have v1_tc : TailClean v1 0 := fun r' hr1 hr2 i hi1 hi2 => by
    rw [v1_mem, read_away vm (by unfold MEMORY_BYTES scratch; omega) (.inl (by unfold scratch; omega))]
    exact tc r' hr1 hr2 i hi1 hi2
  obtain ⟨w, vw, wp, w11, w9, _, _, wrows, wpad, wtc, wdata, wframe⟩ :=
    plain_loop (s := v1) h rfl vr vq rfl rfl v1_row v1_pad v1_tc (by decide) (by decide)
      (by rw [plain_length]; decide) 10 (by decide)
  rw [if_pos rfl] at wp
  have hzero10 : ∀ j, 4 * rowQuads (dpSpan 43 11 11) ≤ j → j < 444 →
      w.getMem (W (scratch 11 + 8 * j)) = 0#64 := by
    intro j hj1 hj2
    rw [plain_bound_eq (by decide)] at hj1
    exact wtc 11 (by decide) (by decide) j hj1 hj2
  have hmod10 : (0xff4a40 + 8 * 1 + (chunks 43 11 0 10).length) % 8 = 0 := by
    have := chunks_size 43 11 0 10; omega
  have hlen11 : (chunks 43 11 0 10).length + 8 * dpSpan 43 11 11 = 12512 := by
    have h1 := chunks_size 43 11 0 10
    have h2 := chunks_size 43 11 0 11
    have h3 := plain_length
    have h4 : dpStart 43 11 (0 + 10 + 1) + dpSpan 43 11 11 = dpStart 43 11 (0 + 11 + 1) := by decide
    omega
  obtain ⟨t, wt, tp, _, t9, trow, tpad, tseg, tframe⟩ :=
    one_row h.engine h.plainLast plainLast_call wp w11 w9 (wrows 10 (by decide)) wpad
      (by decide) (by decide) (by decide) hzero10 hmod10 (by omega)
      (by have : dpSpan 43 11 (10 + 1) = dpSpan 43 11 11 := rfl; omega)
  have tframe_w : MemEqOutside [(scratch 11, scratch 11 + 3552),
      (0xff4a40 + 8 * 1 + (chunks 43 11 0 10).length, 0xff7b28)] w t := by
    intro a ha
    have h4a : 0xff4a40 + 8 * 1 + (chunks 43 11 0 10).length + 8 * dpSpan 43 11 (10 + 1) = 0xff7b28 := by
      have : dpSpan 43 11 (10 + 1) = dpSpan 43 11 11 := rfl; omega
    rw [← h4a] at ha
    exact memEq_widen_row (by unfold rowQuads; exact Nat.min_le_left _ _) tframe a ha
  have t_tc : TailClean t 0 :=
    tailClean_of_row_eq wtc (by decide) (by omega) (by unfold rowQuads; exact Nat.min_le_left _ _)
      (by rw [plain_bound_eq (by decide)]) tframe
  have t_row9 : CellRow t 43 9 9 := fun i hi => by
    rw [tframe_w (W (scratch 9 + 8 * i))]
    · exact wrows 9 (by decide) i hi
    · have ht : (W (scratch 9 + 8 * i)).toNat = scratch 9 + 8 * i :=
        bv_ofNat_toNat_of_lt (by unfold scratch; omega)
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, ht]
      exact ⟨.inl (by unfold scratch; omega), .inl (by unfold scratch; omega)⟩
  have work_v1t : Work (0xff4a40 + 8 * 1) 0xff7b28 v1 t := by
    intro x hx
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at hx
    rw [tframe_w x, wframe x]
    · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      exact ⟨hx.1.imp_right (by unfold scratch; omega), hx.2.imp_right (by omega)⟩
    · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      exact ⟨hx.1.imp_left (by unfold scratch; omega), hx.2.imp_left (by omega)⟩
  have sz : (segment 43 11 0).length = 8 * 1 := by rw [segment_length (by decide), wp_zero]
  have old : DataAt (segment 43 11 0) 0xff4a40 t :=
    work_v1t.keep (fun i hi => by rw [v1_mem]; exact vd i hi) (by decide) (by rw [sz]) (by decide)
  have hkeep10 : DataAt (chunks 43 11 0 10) (0xff4a40 + 8 * 1) t := by
    apply keep_data wdata _ (by unfold MEMORY_BYTES; omega)
    intro x hx _
    exact tframe_w x (by
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      exact ⟨.inr (by unfold scratch; omega), .inl (by omega)⟩)
  have h11 : DataAt (chunks 43 11 0 11) (0xff4a40 + 8 * 1) t := by
    have hmod10' : (chunks 43 11 0 10).length % 8 = 0 := by have := chunks_size 43 11 0 10; omega
    simpa only [chunks, Nat.zero_add] using joinData hkeep10 tseg rfl hmod10'
  have hall : DataAt (dpBytes 43 0 11) 0xff4a40 t := by
    change DataAt (dpPack 43 11 (widths 43 11 11)) 0xff4a40 t
    rw [block0]
    exact joinData old h11 (by rw [sz]) (by rw [sz])
  have hsteps : 2 + 12 + 2 + (2 * 10 + groupCost 43 11 0 10) + runCost 43 11 10 = 22579 := by decide
  have ht9 : 0xff4a40 + 8 * 1 + (chunks 43 11 0 10).length + 8 * dpSpan 43 11 (10 + 1) = 0xff7b28 := by
    have : dpSpan 43 11 (10 + 1) = dpSpan 43 11 11 := rfl; omega
  refine ⟨t, hsteps ▸ ((((su.trans uv).trans hinit).trans vw).trans wt), tp,
    ht9 ▸ t9, tpad, t_tc, t_row9, hall, work_v1t.initial vm (by decide)⟩

theorem middle_run (h : Schedule im) (hp : s.pc = 0x31a0)
    (hd : s.getReg .x9 = W 0xff7b28) (z : CellRow s 43 9 9) (pad : Pad s) (tc : TailClean s 0) :
    ∃ t, Steps im s 7313 7313 t ∧ t.pc = 0x31c0 ∧ t.getReg .x9 = W 0xff8e30 ∧ Pad t ∧
      TailClean t 0 ∧ DataAt middle 0xff7b28 t ∧ Work 0xff7b28 0xff8e30 s t := by
  have su := symRun_sound resumeBBlock h.resumeB s hp trivial
  let u := resumeBBlock.res.toState s
  have hzero0 : ∀ j, 4 * rowQuads (dpSpan 43 9 10) ≤ j → j < 444 →
      u.getMem (W (scratch 10 + 8 * j)) = 0#64 := by
    intro j hj1 hj2
    rw [tailB_bound_eq (n := 0) (by decide)] at hj1
    exact tc 10 (by decide) (by decide) j hj1 hj2
  obtain ⟨v, uv, vp, v11, v9, vrow, vpad, vseg, vframe⟩ :=
    one_row (s := u) h.engine h.tailB (tailB_calls 0 (by decide)) rfl rfl hd z pad
      (by decide) (by decide) (by decide) hzero0 (by decide) (by decide) (by decide)
  have vtc : TailClean v 0 :=
    tailClean_of_row_eq tc (by decide) (by decide) (by unfold rowQuads; exact Nat.min_le_left _ _)
      (by rw [tailB_bound_eq (n := 0) (by decide)]) vframe
  have hzero1 : ∀ j, 4 * rowQuads (dpSpan 43 9 11) ≤ j → j < 444 →
      v.getMem (W (scratch 11 + 8 * j)) = 0#64 := by
    intro j hj1 hj2
    rw [tailB_bound_eq (n := 1) (by decide)] at hj1
    exact vtc 11 (by decide) (by decide) j hj1 hj2
  obtain ⟨t, vt, tp, _, t9, _, tpad, tseg, tframe⟩ :=
    one_row h.engine h.tailB (tailB_calls 1 (by decide)) vp v11 v9 vrow vpad
      (by decide) (by decide) (by decide) hzero1 (by decide) (by decide) (by decide)
  have ttc : TailClean t 0 :=
    tailClean_of_row_eq vtc (by decide) (by decide) (by unfold rowQuads; exact Nat.min_le_left _ _)
      (by rw [tailB_bound_eq (n := 1) (by decide)]) tframe
  have vframe_w : MemEqOutside [(scratch 10, scratch 10 + 3552),
      (0xff7b28, 0xff7b28 + 8 * dpSpan 43 9 10)] s v :=
    memEq_widen_row (by unfold rowQuads; exact Nat.min_le_left _ _) vframe
  have tframe_w : MemEqOutside [(scratch 11, scratch 11 + 3552),
      (0xff7b28 + 8 * dpSpan 43 9 10, 0xff8e30)] v t := by
    intro a ha
    have h4872 : 0xff7b28 + 8 * dpSpan 43 9 10 + 8 * dpSpan 43 9 11 = 0xff8e30 := by rfl
    rw [← h4872] at ha
    exact memEq_widen_row (by unfold rowQuads; exact Nat.min_le_left _ _) tframe a ha
  have hlen0 : (segment 43 9 10).length = 8 * dpSpan 43 9 10 := segment_length (by decide : 1 < 43) 9 10
  have hkeep0 : DataAt (segment 43 9 10) 0xff7b28 t := by
    apply keep_data vseg _ (by rw [hlen0]; decide)
    intro x hx hx2
    rw [hlen0] at hx2
    exact tframe_w x (by
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      exact ⟨.inr (by unfold scratch; omega), .inl (by omega)⟩)
  have hall : DataAt middle 0xff7b28 t := by
    rw [tail_start]
    have hcat := joinData hkeep0 tseg (by rw [hlen0]) (by rw [hlen0]; omega)
    simpa only [chunks, List.nil_append] using hcat
  have hsteps : 2 + runCost 43 9 (9 + 0) + runCost 43 9 (9 + 1) = 7313 := by decide
  have ht9 : 0xff7b28 + 8 * dpSpan 43 9 (9 + 0 + 1) + 8 * dpSpan 43 9 (9 + 1 + 1) = 0xff8e30 := by decide
  have hmid : 0xff7b28 + 8 * dpSpan 43 9 10 ≤ 0xff8e30 := by decide
  refine ⟨t, hsteps ▸ ((su.trans uv).trans vt), tp, ht9 ▸ t9, tpad, ttc, hall, ?_⟩
  intro x hx
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at hx
  rw [tframe_w x, vframe_w x]
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨hx.1.imp_left (by unfold scratch; omega) |>.imp_right (by unfold scratch; omega),
      hx.2.imp_right (by omega)⟩
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨hx.1.imp_left (by unfold scratch; omega), hx.2.imp_left (by omega)⟩

theorem broad_run (h : Schedule im) (hp : s.pc = 0x31c0) (hd : s.getReg .x9 = W 0xff8e30)
    (z : CellRow s 54 10 0) (pad : Pad s) (tc : TailClean s 0) :
    ∃ t, Steps im s 27116 27116 t ∧ t.pc = 0x3208 ∧ t.getReg .x9 = W 0xffcf70 ∧
      DataAt (dpBytes 54 1 11) 0xff8e30 t ∧ Work 0xff8e30 0xffcf70 s t := by
  have sb := symRun_sound resumeCBlock h.resumeC s hp trivial
  let b := resumeCBlock.res.toState s
  have bu := symRun_sound seedCBlock h.seedC b rfl trivial
  obtain ⟨w, vw, wp, wr, wq, _, _, wd, wm⟩ := emit (s := seedCBlock.res.toState b)
    h.engine rfl rfl hd (by rw [wp_zero]; rfl) z (by decide) (by decide) (by decide) (by decide)
    (by rw [wp_zero]; decide)
  rw [wp_zero] at vw wq wm
  have wp' : w.pc = 0x31d0 := by rw [wp]; change (0x31d0#64 &&& ~~~1#64) = 0x31d0#64; rfl
  have hinit := symRun_sound broadInitBlock h.broadInit w wp' trivial
  let w1 := broadInitBlock.res.toState w
  have w1_mem : ∀ a, w1.getMem a = w.getMem a := fun _ => rfl
  have w1_row : CellRow w1 54 10 0 := fun i hi => by
    rw [w1_mem, read_away wm (by unfold MEMORY_BYTES scratch; omega) (.inl (by unfold scratch; omega))]
    exact z i hi
  have w1_pad : Pad w1 := fun k hk j hj l => by
    rw [w1_mem, read_away wm (by unfold MEMORY_BYTES scratch; omega) (.inl (by unfold scratch; omega))]
    exact pad k hk j hj l
  have w1_tc : TailClean w1 0 := fun r' hr1 hr2 i hi1 hi2 => by
    rw [w1_mem, read_away wm (by unfold MEMORY_BYTES scratch; omega) (.inl (by unfold scratch; omega))]
    exact tc r' hr1 hr2 i hi1 hi2
  obtain ⟨z', wz, zp, z11, z9, _, _, zrow, zpad, ztc, zdata, zframe⟩ :=
    broad_loop (s := w1) h rfl wr wq rfl rfl w1_row w1_pad w1_tc (by decide) (by decide)
      (by rw [broad_length]) 9 (by decide)
  rw [if_pos rfl] at zp
  have hmod9 : (0xff8e30 + 8 * 1 + (chunks 54 10 0 9).length) % 8 = 0 := by
    have := chunks_size 54 10 0 9; omega
  have hlen11 : (chunks 54 10 0 9).length + (chunks 54 10 9 2).length = 16696 := by
    have h1 := chunks_size 54 10 0 9
    have h2 := chunks_size 54 10 9 2
    have h3 := chunks_size 54 10 0 11
    have h4 := broad_length
    have h5 : dpStart 54 10 (0 + 9 + 1) = dpStart 54 10 (9 + 1) := rfl
    have h6 : dpStart 54 10 (0 + 11 + 1) = dpStart 54 10 (9 + 2 + 1) := rfl
    omega
  have hchunks_cat : chunks 54 10 0 11 = chunks 54 10 0 9 ++ chunks 54 10 9 2 := by
    simp only [chunks, Nat.zero_add, List.nil_append, List.append_assoc]
  obtain ⟨t, zt, tp, _, t9, _, _, _, tdata, tframe⟩ :=
    rows h.engine h.broadLast 2 broadLast_calls zp z11 z9 zrow zpad ztc
      (by decide) (by decide) (by decide) (by decide) hmod9 (by omega) (by omega)
  have work_w1t : Work (0xff8e30 + 8 * 1) 0xffcf70 w1 t := by
    intro x hx
    simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at hx
    rw [tframe x, zframe x]
    · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      exact ⟨hx.1.imp_right (by unfold scratch; omega), hx.2.imp_right (by omega)⟩
    · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      exact ⟨hx.1.imp_left (by unfold scratch; omega), hx.2.imp_left (by omega) |>.imp_right (by omega)⟩
  have sz : (segment 54 10 0).length = 8 * 1 := by rw [segment_length (by decide), wp_zero]
  have old : DataAt (segment 54 10 0) 0xff8e30 t :=
    work_w1t.keep (fun i hi => by rw [w1_mem]; exact wd i hi) (by decide) (by rw [sz]) (by decide)
  have hkeep9 : DataAt (chunks 54 10 0 9) (0xff8e30 + 8 * 1) t := by
    apply keep_data zdata _ (by unfold MEMORY_BYTES; omega)
    intro x hx _
    exact tframe x (by
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
      exact ⟨.inr (by unfold scratch; omega), .inl (by omega)⟩)
  have h11 : DataAt (chunks 54 10 0 11) (0xff8e30 + 8 * 1) t := by
    have hmod9' : (chunks 54 10 0 9).length % 8 = 0 := by have := chunks_size 54 10 0 9; omega
    rw [hchunks_cat]; exact joinData hkeep9 tdata rfl hmod9'
  have hall : DataAt (dpBytes 54 1 11) 0xff8e30 t := by
    change DataAt (dpPack 54 10 (widths 54 10 11)) 0xff8e30 t
    rw [block0]
    exact joinData old h11 (by rw [sz]) (by rw [sz])
  have hsteps : 2 + 2 + 12 + 2 + (3 * 9 + groupCost 54 10 0 9) + groupCost 54 10 9 2 = 27116 := by decide
  have ht9 : 0xff8e30 + 8 * 1 + (chunks 54 10 0 9).length + (chunks 54 10 9 2).length = 0xffcf70 := by omega
  refine ⟨t, hsteps ▸ (((((sb.trans bu).trans vw).trans hinit).trans wz).trans zt), tp,
    ht9 ▸ t9, hall, work_w1t.initial wm (by decide)⟩


end ShrincsGolfCandidate.S2769.Machine.Vdp
