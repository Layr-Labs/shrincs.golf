-- Modified 2026-12-18 (Yukon, merge M9: kasimir47's verifier from PR 1035 (6439128f)): this file is kasimir47's PR 1035 version (verifier 2,256 code words + 1,296 data bytes = 10,320 bytes), on RKursatV's signer from PR 1037 (92501051).
-- Modified 2026-12-17. Relocate verifier startup by 70 words for the shorter fold of yukonautominer PR 1012.
-- Modified 2026-12-17. Adapt the bounded verifier rows from sharpbound PR 1010 to the PR 1008 rank generator and PR 998 fold generator.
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
-- Modified 2026-12-16 (Yukon, link P3): verifier row-call block as counted loops; base Yukon link P2 on PiHiker PR 984 (3a035605), itself from matejbester PR 974.
-- Modified 2026-12-17 (Yukon, pad chain on PR 993): the verifier code behind the path core moved down by 50 words; addresses and jump words follow.
-- Modified 2026-12-17 (Yukon, path links on PR 993): the verifier code behind the path routes moved down by 164 words; addresses and jump words follow.
-- PiHiker 2026-12-16. Share verifier chain setup just before the two walk loops.
-- Modified 2026-12-16 by PiHiker. Batch row copies in groups of four.
-- Modified 2026-12-16 by PiHiker. Verifier packing after Sikloon-btc PR 980 (f26e9c78aa8), on hashsmasher420 PR 979. Repack the reflected decoder and three helpers.
-- Modified 2026-12-16 by PiHiker. Share the verifier's two WOTS loop bodies with an x1 return link.
-- Modified 2026-12-16 by PiHiker. Verifier groups with one-word seeds.
import ShrincsGolfCandidate.Match.Machine.VdpPrepare

namespace ShrincsGolfCandidate.S2769.Machine.Vdp

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open NttBoot Survive WDp
open DpBoot (saved ScanRegs Apart read_away Pad CellRow scratch window runVal pad_write
  segment emit_segment spanBounds segment_length last)

set_option maxRecDepth 8000
set_option maxHeartbeats 1800000



variable {im : Image} {s u t : MachineState} {d e f w p : Nat}

theorem Work.keep (a : Work d e s t) {xs : List Byte} {b : Nat} (h : DataAt xs b s)
    (lo : 0xff2970 ≤ b) (hi : b+xs.length ≤ d) (lim : d ≤ MEMORY_BYTES) : DataAt xs b t := by
  apply keep_data h _ (by omega)
  intro x hx hy
  exact a x (by simp [scratch];omega)

theorem Work.base (a : Work d e s t) (h : CellRow s w p 0)
    (lo : 0xff2970 ≤ d) : CellRow t w p 0 := by
  intro i hi
  have x : (W (scratch 0 + 8*i)).toNat = scratch 0+8*i :=
    bv_ofNat_toNat_of_lt (by unfold scratch;omega)
  exact (a _ (by simp only [List.forall_mem_cons,x];exact
      ⟨.inl (by unfold scratch;omega),.inl (by unfold scratch;omega),by simp⟩)).trans (h i hi)

theorem Work.link (a : Work d e s u) (b : Work e f u t) (de : d ≤ e) (ef : e ≤ f) : Work d f s t := by
  intro x hx
  simp at hx
  exact (b x (by simp;omega)).trans (a x (by simp;omega))

theorem Work.initial (a : Work (d+8) e u t) (b : MemEqOutside [(d,d+8)] s u) (de : d+8 ≤ e) :
    Work d e s t := by
  intro x hx
  simp at hx
  exact (a x (by simp;omega)).trans (b x (by simp;omega))

theorem wp_zero (w p : Nat) : dpSpan w p 0 = 1 := by
  simp [dpSpan,dpDegree]

theorem block0 (w p : Nat) :
    dpPack w p (widths w p 11) = segment w p 0 ++ chunks w p 0 11 := by
  have a := chunks_pack w p 0 11
  rw [a]
  congr 1
  simp only [DpBoot.segment,DpBoot.last,widths,Nat.zero_sub,Nat.zero_min,List.replicate_zero,List.nil_append]
  rfl

private theorem plain_span_eq {n : Nat} (hn : n < 10) : 22 + 21 * n = dpSpan 43 11 (n + 1) := by
  interval_cases n <;> rfl

private theorem plain_width_eq {n : Nat} (hn : n < 10) : widthAt 43 11 n = 43 := by
  interval_cases n <;> rfl

theorem plain_bound_eq {n : Nat} (hn : n < 11) :
    4 * rowQuads (dpSpan 43 11 (n + 1)) = PlainBound (n + 1) := by
  interval_cases n <;> rfl

theorem tailB_bound_eq {n : Nat} (hn : n < 2) :
    4 * rowQuads (dpSpan 43 9 (9 + n + 1)) = PlainBound (9 + n + 1) := by
  interval_cases n <;> rfl

private theorem broad_span_eq {n : Nat} (hn : n < 9) :
    (53 * (n + 1)) / 2 + 1 = dpSpan 54 10 (n + 1) := by
  interval_cases n <;> rfl

private theorem broad_width_eq {n : Nat} (hn : n < 9) : widthAt 54 10 n = 54 := by
  interval_cases n <;> rfl

private theorem broad_bound_le {n : Nat} (hn : n < 9) :
    PlainBound (n + 1) ≤ 4 * rowQuads (dpSpan 54 10 (n + 1)) := by
  interval_cases n <;> decide

private theorem plus_sub_344 (k : Nat) :
    W (scratch k) + 0xfffffffffffffea8#64 = W (scratch k - 8 * 43) := by
  have hle : 8 * 43 ≤ scratch k := by unfold scratch; omega
  have hsub : W (scratch k) = W (scratch k - 8 * 43) + W (8 * 43) := by
    unfold W; rw [← BitVec.ofNat_add, Nat.sub_add_cancel hle]
  rw [hsub, BitVec.add_assoc]
  exact BitVec.add_zero _

private theorem plus_sub_432 (k : Nat) :
    W (scratch k) + 0xfffffffffffffe50#64 = W (scratch k - 8 * 54) := by
  have hle : 8 * 54 ≤ scratch k := by unfold scratch; omega
  have hsub : W (scratch k) = W (scratch k - 8 * 54) + W (8 * 54) := by
    unfold W; rw [← BitVec.ofNat_add, Nat.sub_add_cancel hle]
  rw [hsub, BitVec.add_assoc]
  exact BitVec.add_zero _

private theorem broad_span_bv {n : Nat} (hn : n < 9) :
    (W (53 * (n + 1)) >>> 1#64) + 1#64 = W (dpSpan 54 10 (n + 1)) := by
  interval_cases n <;> rfl

theorem plain_loop (h : Schedule im) {s : MachineState} {d : Nat}
    (hp : s.pc = 0x3024) (r : s.getReg .x11 = W (scratch 0)) (q : s.getReg .x9 = W d)
    (r22 : s.getReg .x22 = W 22) (r23 : s.getReg .x23 = W 232)
    (row : CellRow s 43 11 0) (pad : Pad s) (tc : TailClean s 0)
    (ad : d % 8 = 0) (dl : 0xff4a40 ≤ d) (du : d + (chunks 43 11 0 11).length ≤ 0xffcf70) :
    ∀ n, n ≤ 10 →
      ∃ t, Steps im s (2 * n + groupCost 43 11 0 n) (2 * n + groupCost 43 11 0 n) t ∧
        t.pc = (if n = 10 then 0x3038 else 0x3024) ∧
        t.getReg .x11 = W (scratch n) ∧
        t.getReg .x9 = W (d + (chunks 43 11 0 n).length) ∧
        t.getReg .x22 = W (22 + 21 * n) ∧ t.getReg .x23 = W 232 ∧
        (∀ j ≤ n, CellRow t 43 11 j) ∧ Pad t ∧ TailClean t 0 ∧
        DataAt (chunks 43 11 0 n) d t ∧
        MemEqOutside [(scratch 1, scratch n + 3552), (d, d + (chunks 43 11 0 n).length)] s t
  | 0, _ => by
    refine ⟨s, Steps.refl s, hp, r, by simpa [chunks] using q, r22, r23, ?_, pad, tc,
      fun i hi => by simp [chunks] at hi, fun _ _ => rfl⟩
    intro j hj; rw [Nat.le_zero.mp hj]; exact row
  | n + 1, hn => by
    have hn10 : n < 10 := by omega
    obtain ⟨u, su, up, u11, u9, u22, u23, urow, upad, utc, udata, uframe⟩ :=
      plain_loop h hp r q r22 r23 row pad tc ad dl du n (by omega)
    rw [if_neg (by omega)] at up
    have hhead := symRun_sound plainHeadBlock h.plainHead u up trivial
    let u1 := plainHeadBlock.res.toState u
    have u1_mem : ∀ a, u1.getMem a = u.getMem a := fun _ => rfl
    have u1_11 : u1.getReg .x11 = W (scratch n) := u11
    have u1_9 : u1.getReg .x9 = W (d + (chunks 43 11 0 n).length) := u9
    have u1_22 : u1.getReg .x22 = W (22 + 21 * n) := u22
    have u1_23 : u1.getReg .x23 = W 232 := u23
    have u1_12 : u1.getReg .x12 = W (scratch n - 8 * widthAt 43 11 n) := by
      change u.getReg .x11 + 0xfffffffffffffea8#64 = _
      rw [u11, plain_width_eq hn10, plus_sub_344]
    have u1_10 : u1.getReg .x10 = W (dpSpan 43 11 (n + 1)) := by
      change u.getReg .x22 = _
      rw [u22, plain_span_eq hn10]
    have hzero : ∀ j, 4 * rowQuads (dpSpan 43 11 (n + 1)) ≤ j → j < 444 →
        u1.getMem (W (scratch (n + 1) + 8 * j)) = 0#64 := by
      intro j hj1 hj2
      rw [u1_mem, plain_bound_eq (by omega)] at *
      exact utc (n + 1) (by omega) (by omega) j hj1 hj2
    have hlen_le : (chunks 43 11 0 (n + 1)).length ≤ (chunks 43 11 0 11).length := by
      have h1 := chunks_size 43 11 0 (n + 1)
      have h2 := chunks_size 43 11 0 11
      have h3 : dpStart 43 11 (0 + (n + 1) + 1) ≤ dpStart 43 11 (0 + 11 + 1) := by
        interval_cases n <;> decide
      omega
    have hseg_len : (chunks 43 11 0 (n + 1)).length =
        (chunks 43 11 0 n).length + 8 * dpSpan 43 11 (n + 1) := by
      simp only [chunks, Nat.zero_add, List.length_append, segment_length (by decide : 1 < 43)]
    have hmod : (d + (chunks 43 11 0 n).length) % 8 = 0 := by
      have := chunks_size 43 11 0 n; omega
    obtain ⟨u2, su2, u2pc, u2_11, u2_9, u2_22, u2_23, u2row, u2pad, u2seg, u2frame⟩ :=
      eval_emit h.engine rfl u1_11 u1_12 u1_10 u1_9 (by intro i hi; rw [u1_mem]; exact urow n (Nat.le_refl _) i hi)
        (by intro k hk j hj l; rw [u1_mem]; exact upad k hk j hj l) (by decide) (by decide) (by omega)
        hzero hmod (by omega) (by omega)
    have u2pc' : u2.pc = 0x3030 := by
      rw [u2pc]; change (0x3030#64 &&& ~~~1#64) = 0x3030#64; rfl
    have htail := symRun_sound plainTailBlock h.plainTail u2 u2pc' trivial
    let t := plainTailBlock.res.toState u2
    have t_mem : ∀ a, t.getMem a = u2.getMem a := fun _ => rfl
    have t_22 : t.getReg .x22 = W (22 + 21 * (n + 1)) := by
      change u2.getReg .x22 + 21#64 = _
      rw [u2_22, u1_22, W, W, ← BitVec.ofNat_add]
      exact congrArg (BitVec.ofNat 64) (by omega)
    have t_pc : t.pc = (if n + 1 = 10 then 0x3038 else 0x3024) := by
      simp only [t, Result.toState_pc, plainTailBlock.res, E.eval, BinOp.eval, CmpOp.eval,
        u2_22, u1_22, u2_23, u1_23, W]
      interval_cases n <;> rfl
    have u2frame_w : MemEqOutside [(scratch (n + 1), scratch (n + 1) + 3552),
        (d + (chunks 43 11 0 n).length, d + (chunks 43 11 0 (n + 1)).length)] u t := by
      intro a ha
      rw [t_mem]
      rw [hseg_len, ← Nat.add_assoc] at ha
      exact memEq_widen_row (by unfold rowQuads; exact Nat.min_le_left _ _) u2frame a ha
    have t_tc : TailClean t 0 := by
      have utc2 : TailClean u2 0 :=
        tailClean_of_row_eq utc (by omega) (by omega) (by unfold rowQuads; exact Nat.min_le_left _ _)
          (by rw [plain_bound_eq (by omega)]) u2frame
      intro r' hr1 hr2 i hi1 hi2; rw [t_mem]; exact utc2 r' hr1 hr2 i hi1 hi2
    have hsteps : 2 * (n + 1) + groupCost 43 11 0 (n + 1) =
        (2 * n + groupCost 43 11 0 n) + 3 + rowCost 43 11 n + 2 := by
      simp only [groupCost, runCost, Nat.zero_add]; omega
    refine ⟨t, hsteps ▸ (((su.trans hhead).trans su2).trans htail), t_pc, u2_11,
      by rw [hseg_len, ← Nat.add_assoc]; exact u2_9, t_22, u2_23.trans u1_23, ?_,
      (fun k hk j hj l => by rw [t_mem]; exact u2pad k hk j hj l), t_tc, ?_, ?_⟩
    · intro j hj
      by_cases hjn : j = n + 1
      · subst hjn; intro i hi; rw [t_mem]; exact u2row i hi
      · intro i hi
        have hjl : j ≤ n := by omega
        rw [u2frame_w (W (scratch j + 8 * i))]
        · exact urow j hjl i hi
        · have ht : (W (scratch j + 8 * i)).toNat = scratch j + 8 * i :=
            bv_ofNat_toNat_of_lt (by unfold scratch; omega)
          simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true, ht]
          exact ⟨.inl (by unfold scratch; omega), .inl (by unfold scratch; omega)⟩
    · have hkeep : DataAt (chunks 43 11 0 n) d t := by
        apply keep_data udata _ (by unfold MEMORY_BYTES; omega)
        intro x hx _
        exact u2frame_w x (by
          simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
          have hscr : scratch (n + 1) + 3552 ≤ d := by
            unfold scratch
            have h1 : 4096 * (n + 1) ≤ 4096 * 10 := Nat.mul_le_mul_left 4096 hn
            exact Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_left h1 _) _) (Nat.le_trans (by decide) dl)
          exact ⟨.inr (Nat.le_trans hscr hx), .inl (by omega)⟩)
      have hseg : DataAt (segment 43 11 (n + 1)) (d + (chunks 43 11 0 n).length) t := by
        intro i hi; rw [t_mem]; exact u2seg i hi
      have hmodn : (chunks 43 11 0 n).length % 8 = 0 := by have := chunks_size 43 11 0 n; omega
      simpa only [chunks, Nat.zero_add] using joinData hkeep hseg rfl hmodn
    · intro x hx
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at hx
      rw [u2frame_w x, uframe x]
      · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
        exact ⟨hx.1.imp_right (by unfold scratch; omega), hx.2.imp_right (by omega)⟩
      · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
        exact ⟨hx.1.imp_left (by unfold scratch; omega), hx.2.imp_left (by omega)⟩

theorem broad_loop (h : Schedule im) {s : MachineState} {d : Nat}
    (hp : s.pc = 0x307c) (r : s.getReg .x11 = W (scratch 0)) (q : s.getReg .x9 = W d)
    (r22 : s.getReg .x22 = W 53) (r23 : s.getReg .x23 = W 530)
    (row : CellRow s 54 10 0) (pad : Pad s) (tc : TailClean s 0)
    (ad : d % 8 = 0) (dl : 0xff4a40 ≤ d) (du : d + (chunks 54 10 0 11).length ≤ 0xffcf70) :
    ∀ n, n ≤ 9 →
      ∃ t, Steps im s (3 * n + groupCost 54 10 0 n) (3 * n + groupCost 54 10 0 n) t ∧
        t.pc = (if n = 9 then 0x3094 else 0x307c) ∧
        t.getReg .x11 = W (scratch n) ∧
        t.getReg .x9 = W (d + (chunks 54 10 0 n).length) ∧
        t.getReg .x22 = W (53 * (n + 1)) ∧ t.getReg .x23 = W 530 ∧
        CellRow t 54 10 n ∧ Pad t ∧ TailClean t n ∧
        DataAt (chunks 54 10 0 n) d t ∧
        MemEqOutside [(scratch 1, scratch n + 3552), (d, d + (chunks 54 10 0 n).length)] s t
  | 0, _ =>
    ⟨s, Steps.refl s, hp, r, by simpa [chunks] using q, r22, r23, row, pad, tc,
      fun i hi => by simp [chunks] at hi, fun _ _ => rfl⟩
  | n + 1, hn => by
    have hn9 : n < 9 := by omega
    obtain ⟨u, su, up, u11, u9, u22, u23, urow, upad, utc, udata, uframe⟩ :=
      broad_loop h hp r q r22 r23 row pad tc ad dl du n (by omega)
    rw [if_neg (by omega)] at up
    have hhead := symRun_sound broadHeadBlock h.broadHead u up trivial
    let u1 := broadHeadBlock.res.toState u
    have u1_mem : ∀ a, u1.getMem a = u.getMem a := fun _ => rfl
    have u1_11 : u1.getReg .x11 = W (scratch n) := u11
    have u1_9 : u1.getReg .x9 = W (d + (chunks 54 10 0 n).length) := u9
    have u1_22 : u1.getReg .x22 = W (53 * (n + 1)) := u22
    have u1_23 : u1.getReg .x23 = W 530 := u23
    have u1_12 : u1.getReg .x12 = W (scratch n - 8 * widthAt 54 10 n) := by
      change u.getReg .x11 + 0xfffffffffffffe50#64 = _
      rw [u11, broad_width_eq hn9, plus_sub_432]
    have u1_10 : u1.getReg .x10 = W (dpSpan 54 10 (n + 1)) := by
      change (u.getReg .x22 >>> 1#64) + 1#64 = _
      rw [u22, broad_span_bv hn9]
    have hzero : ∀ j, 4 * rowQuads (dpSpan 54 10 (n + 1)) ≤ j → j < 444 →
        u1.getMem (W (scratch (n + 1) + 8 * j)) = 0#64 := by
      intro j hj1 hj2
      rw [u1_mem]
      have hbl := broad_bound_le hn9
      exact utc (n + 1) (by omega) (by omega) j (by omega) hj2
    have hlen_le : (chunks 54 10 0 (n + 1)).length ≤ (chunks 54 10 0 11).length := by
      have h1 := chunks_size 54 10 0 (n + 1)
      have h2 := chunks_size 54 10 0 11
      have h3 : dpStart 54 10 (0 + (n + 1) + 1) ≤ dpStart 54 10 (0 + 11 + 1) := by
        interval_cases n <;> decide
      omega
    have hseg_len : (chunks 54 10 0 (n + 1)).length =
        (chunks 54 10 0 n).length + 8 * dpSpan 54 10 (n + 1) := by
      simp only [chunks, Nat.zero_add, List.length_append, segment_length (by decide : 1 < 54)]
    have hmod : (d + (chunks 54 10 0 n).length) % 8 = 0 := by
      have := chunks_size 54 10 0 n; omega
    obtain ⟨u2, su2, u2pc, u2_11, u2_9, u2_22, u2_23, u2row, u2pad, u2seg, u2frame⟩ :=
      eval_emit h.engine rfl u1_11 u1_12 u1_10 u1_9 (by intro i hi; rw [u1_mem]; exact urow i hi)
        (by intro k hk j hj l; rw [u1_mem]; exact upad k hk j hj l) (by decide) (by decide) (by omega)
        hzero hmod (by omega) (by omega)
    have u2pc' : u2.pc = 0x308c := by
      rw [u2pc]; change (0x308c#64 &&& ~~~1#64) = 0x308c#64; rfl
    have htail := symRun_sound broadTailBlock h.broadTail u2 u2pc' trivial
    let t := broadTailBlock.res.toState u2
    have t_mem : ∀ a, t.getMem a = u2.getMem a := fun _ => rfl
    have t_22 : t.getReg .x22 = W (53 * (n + 2)) := by
      change u2.getReg .x22 + 53#64 = _
      rw [u2_22, u1_22, W, W, ← BitVec.ofNat_add]
      exact congrArg (BitVec.ofNat 64) (by omega)
    have t_pc : t.pc = (if n + 1 = 9 then 0x3094 else 0x307c) := by
      simp only [t, Result.toState_pc, broadTailBlock.res, E.eval, BinOp.eval, CmpOp.eval,
        u2_22, u1_22, u2_23, u1_23, W]
      interval_cases n <;> rfl
    have u2frame_w : MemEqOutside [(scratch (n + 1), scratch (n + 1) + 3552),
        (d + (chunks 54 10 0 n).length, d + (chunks 54 10 0 (n + 1)).length)] u t := by
      intro a ha
      rw [t_mem]
      rw [hseg_len, ← Nat.add_assoc] at ha
      exact memEq_widen_row (by unfold rowQuads; exact Nat.min_le_left _ _) u2frame a ha
    have t_tc : TailClean t (n + 1) :=
      tailClean_advance (d := d + (chunks 54 10 0 n).length) (len := 8 * dpSpan 54 10 (n + 1))
        utc (by omega) (by omega) (by simpa only [hseg_len, Nat.add_assoc] using u2frame_w)
    have hsteps : 3 * (n + 1) + groupCost 54 10 0 (n + 1) =
        (3 * n + groupCost 54 10 0 n) + 4 + rowCost 54 10 n + 2 := by
      simp only [groupCost, runCost, Nat.zero_add]; omega
    refine ⟨t, hsteps ▸ (((su.trans hhead).trans su2).trans htail), t_pc, u2_11,
      by rw [hseg_len, ← Nat.add_assoc]; exact u2_9, t_22, u2_23.trans u1_23,
      (fun i hi => by rw [t_mem]; exact u2row i hi),
      (fun k hk j hj l => by rw [t_mem]; exact u2pad k hk j hj l), t_tc, ?_, ?_⟩
    · have hkeep : DataAt (chunks 54 10 0 n) d t := by
        apply keep_data udata _ (by unfold MEMORY_BYTES; omega)
        intro x hx _
        exact u2frame_w x (by
          simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
          have hscr : scratch (n + 1) + 3552 ≤ d := by
            unfold scratch
            have h1 : 4096 * (n + 1) ≤ 4096 * 9 := Nat.mul_le_mul_left 4096 hn
            exact Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_left h1 _) _) (Nat.le_trans (by decide) dl)
          exact ⟨.inr (Nat.le_trans hscr hx), .inl (by omega)⟩)
      have hseg : DataAt (segment 54 10 (n + 1)) (d + (chunks 54 10 0 n).length) t := by
        intro i hi; rw [t_mem]; exact u2seg i hi
      have hmodn : (chunks 54 10 0 n).length % 8 = 0 := by have := chunks_size 54 10 0 n; omega
      simpa only [chunks, Nat.zero_add] using joinData hkeep hseg rfl hmodn
    · intro x hx
      simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true] at hx
      rw [u2frame_w x, uframe x]
      · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
        exact ⟨hx.1.imp_right (by unfold scratch; omega), hx.2.imp_right (by omega)⟩
      · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
        exact ⟨hx.1.imp_left (by unfold scratch; omega), hx.2.imp_left (by omega)⟩


end ShrincsGolfCandidate.S2769.Machine.Vdp
