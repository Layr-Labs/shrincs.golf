-- Modified 2026-12-22 (Yukon, P6e / Cut 1: `row2` direct-to-out row helpers and `vSeq` loop; idea: public notes 43b83921, 14bfdedf)
import ShrincsGolfCandidate.Match.Machine.VdpRoutines

namespace ShrincsGolfCandidate.S2769.Machine.Vdp

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.M167_2832.Machine.Rv
open ShrincsGolfCandidate.S2795.Machine.Base
open NttBoot Survive WDp
open DpBoot (saved ScanRegs Apart read_away Pad CellRow scratch window runVal pad_write
  segment emit_segment spanBounds segment_length last)

set_option maxRecDepth 8000
set_option maxHeartbeats 1800000

variable {im : Image} {a : Word}

def addr (a : Word) (i : Nat) := a + W (4 * i)

theorem addr_succ (a : Word) (i : Nat) : addr a i + 4#64 = addr a (i + 1) := by
  rw [addr, addr, BitVec.add_assoc, Nat.mul_succ, W, W, BitVec.ofNat_add]

theorem Zero.mono {s : MachineState} {m L L' : Nat} (z : Zero s m L) (h : L ≤ L') : Zero s m L' :=
  fun i h1 h2 => z i (by omega) h2

theorem zero_top {s : MachineState} {m L : Nat} (h : 444 ≤ L) : Zero s m L :=
  fun _ _ h2 => absurd h2 (by omega)

theorem zero_of_row {s : MachineState} {w p m L : Nat} (r : CellRow s w p m) (hw : 1 < w)
    (hL : dpDegree w p m < L) : Zero s m L := by
  intro i h1 h2
  rw [r i h2, count_outside hw p m i (by omega)]

theorem tail_of_zero {s : MachineState} {w p k : Nat} (hw : 1 < w) (_hk : k < 11)
    (z : Zero s (k + 1) (2 * r2Pairs w p k)) :
    ∀ i, 2 * r2Pairs w p k ≤ i → i < 444 →
      s.getMem (W (scratch (k + 1) + 8 * i)) = W (count w p (k + 1) i) := by
  intro i h1 h2
  have hgt : dpDegree w p (k + 1) < i := by
    unfold r2Pairs at h1
    split_ifs at h1 with hlt
    · omega
    · omega
  rw [count_outside hw p (k + 1) i hgt]
  exact z i h1 h2

def chunks (w p lo : Nat) : Nat → List Byte
  | 0 => []
  | n + 1 => chunks w p lo n ++ segment w p (lo + n + 1)

theorem chunks_pack (w p lo n : Nat) :
    dpPack w p (widths w p (lo + n)) =
      dpPack w p (widths w p lo) ++ chunks w p lo n := by
  induction n with
  | zero => rw [chunks, Nat.add_zero, List.append_nil]
  | succ n ih =>
    rw [← Nat.add_assoc, widths_succ, dpPack, widths_length, ih, chunks, ← List.append_assoc]
    congr 1
    unfold DpBoot.segment DpBoot.last
    rw [widths_succ, dpRows, List.getLastD_concat]

theorem chunks_size (w p lo n : Nat) :
    8 * dpStart w p (lo + n + 1) = 8 * dpStart w p (lo + 1) + (chunks w p lo n).length := by
  have h := congrArg List.length (chunks_pack w p lo n)
  rw [List.length_append, dpPack_length, dpPack_length, widths_length, widths_length] at h
  exact h

theorem chunks_len_eq (w p lo n : Nat) :
    (chunks w p lo n).length = 8 * dpStart w p (lo + n + 1) - 8 * dpStart w p (lo + 1) := by
  have h := chunks_size w p lo n; omega

theorem chunks_len8 (w p lo n : Nat) : (chunks w p lo n).length % 8 = 0 := by
  have := chunks_size w p lo n; omega

theorem chunks_append (w p lo m : Nat) : ∀ n,
    chunks w p lo (m + n) = chunks w p lo m ++ chunks w p (lo + m) n
  | 0 => by rw [Nat.add_zero, chunks, List.append_nil]
  | n + 1 => by
    rw [← Nat.add_assoc, chunks, chunks_append w p lo m n, chunks, List.append_assoc,
      show lo + (m + n) + 1 = lo + m + n + 1 by omega]

theorem keep_data {xs : List Byte} {base : Nat} {s t : MachineState} (h : DataAt xs base s)
    (keep : ∀ x, base ≤ x.toNat → x.toNat < base + xs.length → t.getMem x = s.getMem x)
    (ub : base + xs.length ≤ MEMORY_BYTES) : DataAt xs base t := by
  intro i hi
  rw [keep]
  · exact h i hi
  · rw [bv_ofNat_toNat_of_lt (by unfold MEMORY_BYTES at ub; omega)]; omega
  · rw [bv_ofNat_toNat_of_lt (by unfold MEMORY_BYTES at ub; omega)]; omega

theorem r2_zero_keep {s t : MachineState} {m L lo n d : Nat} (z : Zero s m L)
    (f : MemEqOutside [(scratch (lo + 1), scratch (lo + n) + 3552), (d, 0xffcf70)] s t)
    (hm : lo + n < m) (hm' : m ≤ 11) (hd : 0xff4a40 ≤ d) : Zero t m L := by
  intro i h1 h2
  rw [f (W (scratch m + 8 * i)) (by
    simp only [List.forall_mem_cons, W, bv_ofNat_toNat_of_lt (n := scratch m + 8 * i) (by unfold scratch; omega)]
    exact ⟨.inr (by unfold scratch; omega), .inl (by unfold scratch; omega), by simp⟩)]
  exact z i h1 h2

theorem r2_row_keep {s t : MachineState} {w p j lo n d : Nat} (h : CellRow s w p j)
    (f : MemEqOutside [(scratch (lo + 1), scratch (lo + n) + 3552), (d, 0xffcf70)] s t)
    (hj : j ≤ lo) (hl : lo ≤ 11) (hd : 0xff4a40 ≤ d) : CellRow t w p j := by
  intro i hi
  rw [f (W (scratch j + 8 * i)) (by
    simp only [List.forall_mem_cons, W, bv_ofNat_toNat_of_lt (n := scratch j + 8 * i) (by unfold scratch; omega)]
    exact ⟨.inl (by unfold scratch; omega), .inl (by unfold scratch; omega), by simp⟩)]
  exact h i hi

def RowGrp (w p lo n d : Nat) (s t : MachineState) : Prop :=
  t.getReg .x9 = W (d + (chunks w p lo n).length) ∧
  (∀ j, lo ≤ j → j ≤ lo + n → CellRow t w p j) ∧ Pad t ∧ DataAt (chunks w p lo n) d t ∧
  MemEqOutside [(scratch (lo + 1), scratch (lo + n) + 3552), (d, 0xffcf70)] s t

theorem scratch_mono {i j : Nat} (h : i ≤ j) : scratch i ≤ scratch j := by
  unfold scratch; omega

theorem r2_extend_frame {s u t : MachineState} {lo n d len : Nat}
    (f : MemEqOutside [(scratch (lo + 1), scratch (lo + n) + 3552), (d, 0xffcf70)] s u)
    (g : MemEqOutside [(scratch (lo + n + 1), scratch (lo + n + 1) + 3552), (d + len, 0xffcf70)] u t) :
    MemEqOutside [(scratch (lo + 1), scratch (lo + n + 1) + 3552), (d, 0xffcf70)] s t := by
  intro x hx
  simp only [List.forall_mem_cons] at hx
  have a : scratch (lo + 1) ≤ scratch (lo + n + 1) := scratch_mono (by omega)
  have b : scratch (lo + n) + 3552 ≤ scratch (lo + n + 1) + 3552 :=
    Nat.add_le_add_right (scratch_mono (by omega)) _
  exact (g x (by
    simp only [List.forall_mem_cons]
    exact ⟨hx.1.imp_left (fun h => lt_of_lt_of_le h a), hx.2.1.imp_left (by omega), by simp⟩)).trans
    (f x (by
      simp only [List.forall_mem_cons]
      exact ⟨hx.1.imp_right (fun h => le_trans b h), hx.2.1, by simp⟩))

theorem r2_one_step (he : Engine im) {s : MachineState} {w p k d : Nat}
    (hp : s.pc = 0x2ab0) (h11 : s.getReg .x11 = W (scratch k))
    (h9 : s.getReg .x9 = W d) (h10 : s.getReg .x10 = W (dpSpan w p (k + 1)))
    (h20 : s.getReg .x20 = -W (8 * widthAt w p k))
    (hrow : CellRow s w p k) (hpad : Pad s) (hz : Zero s (k + 1) (2 * r2Pairs w p k))
    (hw : 1 < w) (lim : w ≤ 54) (hk : k < 11)
    (hsp' : dpSpan w p (k + 1) ≤ 2 * r2Pairs w p k)
    (ad : d % 8 = 0) (dl : 0xff4a40 ≤ d) (hd : d + 16 * r2Pairs w p k ≤ 0xffcf70) :
    ∃ t, Steps im s (r2Cost w p k) (r2Cost w p k) t ∧
      t.pc = (s.getReg .x1 &&& ~~~1#64) ∧
      t.getReg .x11 = W (scratch (k + 1)) ∧ t.getReg .x9 = W (d + 8 * dpSpan w p (k + 1)) ∧
      RegsPreserved r2Used s t ∧
      CellRow t w p (k + 1) ∧ Pad t ∧ DataAt (segment w p (k + 1)) d t ∧
      MemEqOutside [(scratch (k + 1), scratch (k + 1) + 3552), (d, 0xffcf70)] s t := by
  obtain ⟨t, st, tp, t11, t9, tr, tc, tz, td, tm⟩ :=
    row2_run he hp h11 h9 h10 h20 hrow hpad (tail_of_zero hw hk hz) hw lim hk hsp' ad dl hd
  exact ⟨t, st, tp, t11, t9, tr, tc, tz, td, fun x hx =>
    tm x (by
      simp only [List.forall_mem_cons] at hx ⊢
      exact ⟨hx.1, hx.2.1.imp_right (by omega), by simp⟩)⟩

theorem r2_join_one {w p lo n d : Nat} {s u t : MachineState}
    (f : RowGrp w p lo n d s u)
    (g9 : t.getReg .x9 = W (d + (chunks w p lo n).length + 8 * dpSpan w p (lo + n + 1)))
    (gc : CellRow t w p (lo + n + 1)) (gz : Pad t)
    (gd : DataAt (segment w p (lo + n + 1)) (d + (chunks w p lo n).length) t)
    (gm : MemEqOutside [(scratch (lo + n + 1), scratch (lo + n + 1) + 3552),
      (d + (chunks w p lo n).length, 0xffcf70)] u t)
    (hw : 1 < w) (hk : lo + n < 11) (dl : 0xff4a40 ≤ d)
    (du : d + (chunks w p lo (n + 1)).length ≤ 0xffcf70) :
    RowGrp w p lo (n + 1) d s t := by
  rw [chunks, List.length_append, segment_length hw] at du
  refine ⟨?_, ?_, gz, ?_, r2_extend_frame f.2.2.2.2 gm⟩
  · rw [chunks, List.length_append, segment_length hw, ← Nat.add_assoc]; exact g9
  · intro j hj hj'
    by_cases e : j = lo + n + 1
    · rwa [e]
    · exact r2_row_keep (f.2.1 j hj (by omega)) gm (by omega) (by omega) (by omega)
  · have old : DataAt (chunks w p lo n) d t := by
      apply keep_data f.2.2.2.1 _ (by unfold MEMORY_BYTES; omega)
      intro x hx hx'
      have hs : scratch (lo + n + 1) + 3552 ≤ d :=
        Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left 4096 hk) 0xfe0800) 3552)
          (Nat.le_trans (by decide : 0xfe0800 + 4096 * 11 + 3552 ≤ 0xff4a40) dl)
      exact gm x (by
        intro r hr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact Or.inr (le_trans hs hx)
        · rcases List.mem_cons.mp hr with rfl | hr
          · exact Or.inl hx'
          · exact nomatch hr)
    rw [chunks]
    exact joinData old gd rfl (chunks_len8 w p lo n)

def vSeqCode : List (BitVec 32) := [
  0x000b0513#32, 0xf05ff0ef#32, 0x017b0b33#32, 0x417c0bb3#32, 0xff9b18e3#32, 0x000d0067#32]

shrincs_block vSeqHead := symRun {} (vSeqCode.take 2) 0x2ba8#64 2
shrincs_block vSeqTail := symRun {} ((vSeqCode.drop 2).take 3) 0x2bb0#64 3
shrincs_block vSeqRet := symRun {} (vSeqCode.drop 5) 0x2bbc#64 1

def tog (v c i : Nat) : Nat := if i % 2 = 0 then v else c - v

theorem tog_succ {v c : Nat} (h : v ≤ c) (i : Nat) : tog v c (i + 1) = c - tog v c i := by
  unfold tog; split <;> split <;> omega

theorem tog_le {v c : Nat} (h : v ≤ c) (i : Nat) : tog v c i ≤ c := by
  unfold tog; split <;> omega

def vSeqCost (w p lo : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => vSeqCost w p lo n + (r2Cost w p (lo + n) + 5)

theorem vSeq_run (he : Engine im) (hseq : CodeAt im 0x2ba8 vSeqCode)
    {w p lo d v c L wd : Nat} (n : Nat) {s : MachineState}
    (h1n : 1 ≤ n)
    (spans : ∀ i < n, widthAt w p (lo + i) = wd ∧
      (i + 1 < n → dpSpan w p (lo + i + 1) + tog v c i = dpSpan w p (lo + i + 2) ∧ dpSpan w p (lo + i + 2) ≠ L) ∧
      (i + 1 = n → dpSpan w p (lo + i + 1) + tog v c i = L))
    (hp : s.pc = 0x2ba8) (h11 : s.getReg .x11 = W (scratch lo)) (h9 : s.getReg .x9 = W d)
    (h20 : s.getReg .x20 = -W (8 * wd)) (h22 : s.getReg .x22 = W (dpSpan w p (lo + 1)))
    (h23 : s.getReg .x23 = W v) (h24 : s.getReg .x24 = W c) (h25 : s.getReg .x25 = W L)
    (hrow : CellRow s w p lo) (hpad : Pad s)
    (hzs : ∀ j < n, Zero s (lo + j + 1) (2 * r2Pairs w p (lo + j)))
    (hw : 1 < w) (lim : w ≤ 54) (hk : lo + n ≤ 11)
    (hsp' : ∀ k < 11, dpSpan w p (k + 1) ≤ 2 * r2Pairs w p k)
    (ad : d % 8 = 0) (dl : 0xff4a40 ≤ d)
    (hd : ∀ j < n, d + (chunks w p lo j).length + 16 * r2Pairs w p (lo + j) ≤ 0xffcf70)
    (vc : v ≤ c) (cb : c ≤ 2 ^ 32) (Lb : L < 2 ^ 32) :
    ∃ t, Steps im s (vSeqCost w p lo n + 1) (vSeqCost w p lo n + 1) t ∧
      t.pc = (s.getReg .x26 &&& ~~~1#64) ∧
      t.getReg .x11 = W (scratch (lo + n)) ∧
      t.getReg .x20 = -W (8 * wd) ∧
      t.getReg .x7 = s.getReg .x7 ∧
      t.getReg .x21 = s.getReg .x21 ∧
      t.getReg .x26 = s.getReg .x26 ∧
      RowGrp w p lo n d s t := by
  have aux : ∀ m, m ≤ n → ∃ u,
      Steps im s (vSeqCost w p lo m) (vSeqCost w p lo m) u ∧
      u.pc = (if m = n then 0x2bbc else 0x2ba8) ∧
      u.getReg .x11 = W (scratch (lo + m)) ∧
      u.getReg .x20 = -W (8 * wd) ∧
      u.getReg .x7 = s.getReg .x7 ∧
      u.getReg .x21 = s.getReg .x21 ∧
      (m < n → u.getReg .x22 = W (dpSpan w p (lo + m + 1))) ∧
      u.getReg .x23 = W (tog v c m) ∧
      u.getReg .x24 = W c ∧ u.getReg .x25 = W L ∧ u.getReg .x26 = s.getReg .x26 ∧
      RowGrp w p lo m d s u := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨s, Steps.refl _, by rw [if_neg (by omega)]; exact hp, h11, h20, rfl, rfl, fun _ => h22, h23, h24, h25, rfl,
        by simpa [chunks] using h9, fun j hj hj' => by rwa [show j = lo by omega], hpad,
        fun i hi => by change 8 * i < 0 at hi; omega, fun _ _ => rfl⟩
    | succ m ih =>
      intro hm
      obtain ⟨u, su, up, u11, u20, u7, u21, u22h, u23, u24, u25, u26, grp⟩ := ih (by omega)
      have u22 := u22h (by omega)
      rw [if_neg (by omega)] at up
      obtain ⟨hwd, hcont, hlast⟩ := spans m (by omega)
      have sh := symRun_sound vSeqHead (CodeAt.sub hseq 0 2 (by decide)) u up trivial
      let u1 := vSeqHead.res.toState u
      have u1r : RegsPreserved [.x1, .x10] u u1 := SymState.regsPreserved rfl u _
      have u1m : ∀ x, u1.getMem x = u.getMem x := fun _ => rfl
      have h10' : u1.getReg .x10 = W (dpSpan w p (lo + m + 1)) := u22
      have h20' : u1.getReg .x20 = -W (8 * widthAt w p (lo + m)) := by rw [hwd]; exact u20
      have z_m : Zero u1 (lo + m + 1) (2 * r2Pairs w p (lo + m)) :=
        r2_zero_keep (hzs m (by omega)) grp.2.2.2.2 (by omega) (by omega) dl
      have hd_m := hd m (by omega)
      have hd_al : (d + (chunks w p lo m).length) % 8 = 0 := by have := chunks_len8 w p lo m; omega
      obtain ⟨u2, s2, p2, r11, r9, tr2, tc2, tz2, td2, tm2⟩ :=
        r2_one_step he (s := u1) rfl ((u1r .x11 (by decide)).trans u11) grp.1 h10' h20' (grp.2.1 _ (by omega) le_rfl) grp.2.2.1 z_m
          hw lim (by omega) (hsp' (lo + m) (by omega)) hd_al (by omega) hd_m
      have p2' : u2.pc = 0x2bb0 := by rw [p2]; change (0x2bb0#64 : Word) &&& ~~~1#64 = _; decide
      have st := symRun_sound vSeqTail (CodeAt.sub hseq 2 3 (by decide)) u2 p2' trivial
      let v1 := vSeqTail.res.toState u2
      have v1r : RegsPreserved [.x22, .x23] u2 v1 := SymState.regsPreserved rfl u2 _
      have u2_22 : u2.getReg .x22 = W (dpSpan w p (lo + m + 1)) := (tr2 .x22 (by decide)).trans u22
      have u2_23 : u2.getReg .x23 = W (tog v c m) := (tr2 .x23 (by decide)).trans u23
      have u2_24 : u2.getReg .x24 = W c := (tr2 .x24 (by decide)).trans u24
      have u2_25 : u2.getReg .x25 = W L := (tr2 .x25 (by decide)).trans u25
      have u2_26 : u2.getReg .x26 = s.getReg .x26 := (tr2 .x26 (by decide)).trans u26
      have hsp1 := (spanBounds w p (lo + m + 1)).2
      have htl := tog_le vc m
      have hsum_eq : u2.getReg .x22 + u2.getReg .x23 = W (dpSpan w p (lo + m + 1) + tog v c m) := by
        rw [u2_22, u2_23]; unfold W; rw [BitVec.ofNat_add]
      have v1_22 : v1.getReg .x22 = W (dpSpan w p (lo + m + 1) + tog v c m) := hsum_eq
      have v1_23 : v1.getReg .x23 = W (tog v c (m + 1)) := by
        change u2.getReg .x24 - u2.getReg .x23 = _
        rw [u2_24, u2_23, tog_succ vc]; exact bv_ofNat_sub htl (by omega)
      have v1_pc : v1.pc = if m + 1 = n then 0x2bbc else 0x2ba8 := by
        change (if (u2.getReg .x22 + u2.getReg .x23 != u2.getReg .x25) = true then 0x2ba8#64 else 0x2bbc#64) = _
        rw [hsum_eq, u2_25]
        by_cases he : m + 1 = n
        · rw [if_pos he, hlast he, bne_self_eq_false]; rfl
        · obtain ⟨hsp, hne⟩ := hcont (by omega)
          rw [if_neg he, hsp, if_pos (by
            rw [bne_iff_ne]
            intro e; have := congrArg BitVec.toNat e
            have hsp2 := (spanBounds w p (lo + m + 2)).2
            rw [W, W, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)] at this
            exact hne this)]; rfl
      have du' : d + (chunks w p lo (m + 1)).length ≤ 0xffcf70 := by
        rw [chunks, List.length_append, segment_length hw]
        have := hsp' (lo + m) (by omega)
        omega
      have grp' := r2_join_one grp r9 tc2 tz2 td2 tm2 hw (by omega) dl du'
      refine ⟨v1, Steps.of_eq (((su.trans sh).trans s2).trans st)
        (by rw [show vSeqHead.res.steps = 2 from rfl, show vSeqTail.res.steps = 3 from rfl, vSeqCost]; omega)
        (by rw [show vSeqHead.res.cycles = 2 from rfl, show vSeqTail.res.cycles = 3 from rfl, vSeqCost]; omega),
        v1_pc, (v1r .x11 (by decide)).trans r11,
        (v1r .x20 (by decide)).trans ((tr2 .x20 (by decide)).trans u20),
        (v1r .x7 (by decide)).trans ((tr2 .x7 (by decide)).trans u7),
        (v1r .x21 (by decide)).trans ((tr2 .x21 (by decide)).trans u21),
        fun hlt => by rw [v1_22, (hcont hlt).1, show lo + (m + 1) + 1 = lo + m + 2 by omega], v1_23,
        (v1r .x24 (by decide)).trans u2_24, (v1r .x25 (by decide)).trans u2_25,
        (v1r .x26 (by decide)).trans u2_26, grp'⟩
  obtain ⟨u, su, up, u11, u20, u7, u21, _, _, _, _, u26, grp⟩ := aux n le_rfl
  rw [if_pos rfl] at up
  have sr := symRun_sound vSeqRet (CodeAt.sub hseq 5 1 (by decide)) u up trivial
  let t := vSeqRet.res.toState u
  have tp : t.pc = s.getReg .x26 &&& ~~~1#64 := by
    change u.getReg .x26 &&& ~~~1#64 = _; rw [u26]
  exact ⟨t, Steps.of_eq (su.trans sr) rfl rfl, tp, u11, u20, u7, u21, u26, grp⟩

end ShrincsGolfCandidate.S2769.Machine.Vdp
