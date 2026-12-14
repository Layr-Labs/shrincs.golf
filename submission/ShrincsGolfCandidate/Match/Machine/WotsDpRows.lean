import ShrincsGolfCandidate.Match.Machine.WotsDpTab

/-! # Lane W: the loops of `build_dp0_only` -/

namespace ShrincsGolfCandidate.S2769.Machine.WDp

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.WotsCode ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs
open ShrincsGolfCandidate.S2769.Machine.VmSafe

set_option maxRecDepth 8000

/-- Rows `0, ..., k` and the first `n` entries of row `k + 1` are written; the rest is zero. -/
def Filled (tbl w N k n : Nat) (s : MachineState) : Prop := ∀ i ≤ 11, ∀ y < 64 + N,
  s.getMem (BitVec.ofNat 64 (cell tbl i y)) = if 64 ≤ y ∧ (i ≤ k ∨ i = k + 1 ∧ y < 64 + n) then BitVec.ofNat 64 (cntW w i (y - 64)) else 0#64

/-- The running sum before entry `n`. -/
def run (w k n : Nat) : Nat := if n = 0 then 0 else cntW w (k + 1) (n - 1)

theorem run_step {w : Nat} (hw : 0 < w) (k n : Nat) : BitVec.ofNat 64 (run w k n) + BitVec.ofNat 64 (cntW w k n) -
    (if w ≤ n then BitVec.ofNat 64 (cntW w k (n - w)) else 0#64) = BitVec.ofNat 64 (cntW w (k + 1) n) := by
  have h : run w k n + cntW w k n = cntW w (k + 1) n + if w ≤ n then cntW w k (n - w) else 0 := by
    rcases n with _ | n
    · rw [run, if_pos rfl, if_neg (by omega), cnt_first hw, Nat.zero_add, Nat.add_zero]
    · rw [cnt_step, run, if_neg (by omega)]; rfl
  rw [ofNat_add, h, show (if w ≤ n then BitVec.ofNat 64 (cntW w k (n - w)) else 0#64) = BitVec.ofNat 64 (if w ≤ n then cntW w k (n - w) else 0) by split_ifs <;> rfl,
    ← ofNat_add, BitVec.add_sub_cancel]

/-- What one entry does to the table. -/
theorem fill_step {tbl w N k n : Nat} (ht : tbl ≤ 0x28000) (hw0 : 0 < w) (hw : w ≤ 54) (hN : N ≤ 448) (hk : k ≤ 10) (hn : n < N) {s t : MachineState}
    (hf : Filled tbl w N k n s) {v : Word} (hv : v = BitVec.ofNat 64 (run w k n) + s.getMem (BitVec.ofNat 64 (cell tbl k (64 + n))) - s.getMem (BitVec.ofNat 64 (cell tbl k (64 + n - w))))
    (hm : ∀ a, t.getMem a = if a = BitVec.ofNat 64 (cell tbl (k + 1) (64 + n)) then v else s.getMem a) :
    v = BitVec.ofNat 64 (run w k (n + 1)) ∧ Filled tbl w N k (n + 1) t ∧ MemEqOutside [(tbl, tbl + 0x18000)] s t := by
  have hv' : v = BitVec.ofNat 64 (cntW w (k + 1) n) := by
    rw [hv, hf k (by omega) _ (by omega), hf k (by omega) _ (by omega), if_pos ⟨by omega, by omega⟩, Nat.add_sub_cancel_left, ← run_step hw0]
    congr 1
    by_cases h : w ≤ n
    · rw [if_pos h, if_pos ⟨by omega, by omega⟩, show 64 + n - w - 64 = n - w by omega]
    · rw [if_neg h, if_neg (by omega)]
  refine ⟨hv', fun i hi y hy => ?_, fun a ha => ?_⟩
  · rw [hm]
    by_cases e : i = k + 1 ∧ y = 64 + n
    · obtain ⟨rfl, rfl⟩ := e
      rw [if_pos rfl, if_pos ⟨by omega, by omega⟩, hv', Nat.add_sub_cancel_left]
    · rw [if_neg (ofNat_ne (by unfold cell; omega) (by unfold cell; omega) (by unfold cell; omega)), hf i hi y hy]
      exact if_congr (by omega) rfl rfl
  · rw [hm, if_neg]
    rintro rfl
    have := ha _ List.mem_cons_self
    rw [bv_ofNat_toNat_of_lt (by unfold cell; omega)] at this
    unfold cell at this; simp only at this; omega

def sumClob : List Reg := [.x5, .x6, .x7, .x10, .x28, .x30]

section
variable {image : Image} {Pc : Word → Prop} {b : Word} (hc : CodeAt image b CODE_build_dp0_only)
  (hPc : ∀ i < CODE_build_dp0_only.length, Pc (b + BitVec.ofNat 64 (4 * i)))
  {tbl w N k : Nat} (h8 : tbl % 8 = 0) (ht : tbl ≤ 0x28000) (hw0 : 0 < w) (hw : w ≤ 54)
  (hN : N ≤ 448) (hk : k ≤ 10)
include hc hPc h8 ht hw0 hw hN hk

/-- Four entries. -/
theorem quad_run {M : Nat} (hMN : M ≤ N) (n : Nat) (hn : n + 4 ≤ M) (s : MachineState) (hpc : s.pc = b + BitVec.ofNat 64 (4 * 19)) (hf : Filled tbl w N k n s)
    (h7 : s.getReg .x7 = BitVec.ofNat 64 (run w k n)) (h28 : s.getReg .x28 = BitVec.ofNat 64 (cell tbl k (64 + n)))
    (h30 : s.getReg .x30 = BitVec.ofNat 64 (cell tbl k (64 + n - w))) (h10 : s.getReg .x10 = BitVec.ofNat 64 (cell tbl (k + 1) (64 + n)))
    (h31 : s.getReg .x31 = BitVec.ofNat 64 (cell tbl k (64 + M))) :
    ∃ t, PSteps image Pc s 24 24 t ∧ t.pc = (if n + 4 < M then b + BitVec.ofNat 64 (4 * 19) else b + BitVec.ofNat 64 (4 * 43)) ∧ Filled tbl w N k (n + 4) t ∧
      t.getReg .x7 = BitVec.ofNat 64 (run w k (n + 4)) ∧ t.getReg .x28 = BitVec.ofNat 64 (cell tbl k (64 + (n + 4))) ∧
      t.getReg .x30 = BitVec.ofNat 64 (cell tbl k (64 + (n + 4) - w)) ∧ t.getReg .x10 = BitVec.ofNat 64 (cell tbl (k + 1) (64 + (n + 4))) ∧
      RegsPreserved sumClob s t ∧ MemEqOutside [(tbl, tbl + 0x18000)] s t := by
  have bP : cell tbl k (64 + n) % 8 = 0 ∧ cell tbl k (64 + n) + 32 ≤ VM_LO := by unfold cell VM_LO; omega
  have bQ : cell tbl k (64 + n - w) % 8 = 0 ∧ cell tbl k (64 + n - w) + 32 ≤ VM_LO := by unfold cell VM_LO; omega
  have bR : cell tbl (k + 1) (64 + n) % 8 = 0 ∧ cell tbl (k + 1) (64 + n) + 32 ≤ VM_LO := by unfold cell VM_LO; omega
  have aP : ∀ j, cell tbl k (64 + n) + 8 * j = cell tbl k (64 + (n + j)) := fun j => by unfold cell; omega
  have aQ : ∀ j, cell tbl k (64 + n - w) + 8 * j = cell tbl k (64 + (n + j) - w) := fun j => by unfold cell; omega
  have aR : ∀ j, cell tbl (k + 1) (64 + n) + 8 * j = cell tbl (k + 1) (64 + (n + j)) := fun j => by unfold cell; omega
  obtain ⟨t0, s0, p0, v0, r0, m0⟩ := elem0 hc hPc s hpc h28 h30 h10 bP bQ bR
  rw [aR 0] at m0
  obtain ⟨e0, f0, o0⟩ := fill_step ht hw0 hw hN hk (by omega) hf (by rw [h7, aP 0, aQ 0]; rfl) m0
  obtain ⟨t1, s1, p1, v1, r1, m1⟩ := elem1 hc hPc t0 p0 ((r0 _ (by decide)).trans h28) ((r0 _ (by decide)).trans h30) ((r0 _ (by decide)).trans h10) bP bQ bR
  rw [aR 1] at m1
  obtain ⟨e1, f1, o1⟩ := fill_step ht hw0 hw hN hk (by omega) f0 (by rw [v0, e0, aP 1, aQ 1]) m1
  obtain ⟨t2, s2, p2, v2, r2, m2⟩ := elem2 hc hPc t1 p1 ((r1 _ (by decide)).trans ((r0 _ (by decide)).trans h28)) ((r1 _ (by decide)).trans ((r0 _ (by decide)).trans h30))
    ((r1 _ (by decide)).trans ((r0 _ (by decide)).trans h10)) bP bQ bR
  rw [aR 2] at m2
  obtain ⟨e2, f2, o2⟩ := fill_step ht hw0 hw hN hk (by omega) f1 (by rw [v1, e1, aP 2, aQ 2]) m2
  have id3 : ∀ r ∈ [Reg.x5, .x6, .x7], r ∈ [Reg.x5, .x6, .x7] := fun _ h => h
  have R2 := (r0.trans r1 id3 id3).trans r2 id3 id3
  obtain ⟨t3, s3, p3, v3, r3, m3⟩ := elem3 hc hPc t2 p2 ((R2 _ (by decide)).trans h28) ((R2 _ (by decide)).trans h30) ((R2 _ (by decide)).trans h10) bP bQ bR
  rw [aR 3] at m3
  obtain ⟨e3, f3, o3⟩ := fill_step ht hw0 hw hN hk (by omega) f2 (by rw [v2, e2, aP 3, aQ 3]) m3
  have R3 := R2.trans r3 id3 id3
  obtain ⟨t4, s4, p4, w10, w28, w30, r4, m4⟩ := dpS_run hc hPc t3 p3
  rw [R3 .x28 (by decide), h28, show (32#64 : Word) = BitVec.ofNat 64 (8 * 4) from rfl, ofNat_add, aP 4] at w28 p4
  rw [R3 .x31 (by decide), h31, ofNat_ult (by unfold cell; omega) (by unfold cell; omega)] at p4
  rw [R3 .x30 (by decide), h30, show (32#64 : Word) = BitVec.ofNat 64 (8 * 4) from rfl, ofNat_add, aQ 4] at w30
  rw [R3 .x10 (by decide), h10, show (32#64 : Word) = BitVec.ofNat 64 (8 * 4) from rfl, ofNat_add, aR 4] at w10
  refine ⟨t4, (((s0.trans s1).trans s2).trans s3).trans s4, ?_, fun i hi y hy => (m4 _).trans (f3 i hi y hy), (r4 _ (by decide)).trans (v3.trans e3), w28, w30, w10,
    R3.trans r4 (by decide) (by decide), fun a ha => (m4 a).trans ((o3 a ha).trans ((o2 a ha).trans ((o1 a ha).trans (o0 a ha))))⟩
  rw [p4]
  exact if_congr (by rw [decide_eq_true_eq]; unfold cell; omega) rfl rfl

/-- One row: `M = n + 4 (c + 1)` entries. -/
theorem sum_run {M : Nat} (hMN : M ≤ N) : ∀ (c n : Nat) (s : MachineState), n + 4 * (c + 1) = M → s.pc = b + BitVec.ofNat 64 (4 * 19) → Filled tbl w N k n s →
    s.getReg .x7 = BitVec.ofNat 64 (run w k n) → s.getReg .x28 = BitVec.ofNat 64 (cell tbl k (64 + n)) →
    s.getReg .x30 = BitVec.ofNat 64 (cell tbl k (64 + n - w)) → s.getReg .x10 = BitVec.ofNat 64 (cell tbl (k + 1) (64 + n)) →
    s.getReg .x31 = BitVec.ofNat 64 (cell tbl k (64 + M)) →
    ∃ t, PSteps image Pc s (24 * (c + 1)) (24 * (c + 1)) t ∧ t.pc = b + BitVec.ofNat 64 (4 * 43) ∧ Filled tbl w N k M t ∧
      RegsPreserved sumClob s t ∧ MemEqOutside [(tbl, tbl + 0x18000)] s t := by
  intro c
  induction c with
  | zero =>
    intro n s hM hpc hf h7 h28 h30 h10 h31
    obtain ⟨t, s1, p1, f1, -, -, -, -, r1, m1⟩ := quad_run hc hPc h8 ht hw0 hw hN hk hMN n (by omega) s hpc hf h7 h28 h30 h10 h31
    rw [if_neg (by omega)] at p1
    exact ⟨t, s1, p1, (show n + 4 = M by omega) ▸ f1, r1, m1⟩
  | succ c ih =>
    intro n s hM hpc hf h7 h28 h30 h10 h31
    obtain ⟨t, s1, p1, f1, g7, g28, g30, g10, r1, m1⟩ := quad_run hc hPc h8 ht hw0 hw hN hk hMN n (by omega) s hpc hf h7 h28 h30 h10 h31
    rw [if_pos (by omega)] at p1
    obtain ⟨u, s2, p2, f2, r2, m2⟩ := ih (n + 4) t (by omega) p1 f1 g7 g28 g30 g10 ((r1 _ (by decide)).trans h31)
    exact ⟨u, (s1.trans s2).of_eq (by omega) (by omega), p2, f2, r1.trans r2 (fun _ h => h) (fun _ h => h), m1.trans m2⟩
end

/-- Cycles of the rows `k + 1, ..., k + c`. -/
def rowsCost (w V : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | c + 1, k => 19 + 6 * rowN w V k + rowsCost w V c (k + 1)

/-- The row loop. -/
theorem rows_run {image : Image} {Pc : Word → Prop} {b : Word} (hc : CodeAt image b CODE_build_dp0_only)
    (hPc : ∀ i < CODE_build_dp0_only.length, Pc (b + BitVec.ofNat 64 (4 * i)))
    {tbl w V : Nat} (h8 : tbl % 8 = 0) (ht : tbl ≤ 0x28000) (hw0 : 0 < w)
    (hw : w ≤ 54) (hV : V ≤ 445) : ∀ (c k : Nat) (s : MachineState), k + c = 10 → s.pc = b + BitVec.ofNat 64 (4 * 6) → Filled tbl w (V / 4 * 4 + 4) k 0 s →
    s.getReg .x11 = BitVec.ofNat 64 11 → s.getReg .x13 = BitVec.ofNat 64 V → s.getReg .x14 = BitVec.ofNat 64 (w - 1) → s.getReg .x15 = BitVec.ofNat 64 (8 * w) →
    s.getReg .x16 = BitVec.ofNat 64 (k + 1) → s.getReg .x17 = BitVec.ofNat 64 (cell tbl k 64) →
    ∃ t n cyc, n ≤ rowsCost w V (c + 1) k ∧ cyc ≤ rowsCost w V (c + 1) k ∧ PSteps image Pc s n cyc t ∧ t.pc = b + BitVec.ofNat 64 (4 * 46) ∧
      Filled tbl w (V / 4 * 4 + 4) 11 0 t ∧ RegsPreserved leafClob s t ∧ MemEqOutside [(tbl, tbl + 0x18000)] s t := by
  have row : ∀ (k : Nat) (s : MachineState), k ≤ 10 → s.pc = b + BitVec.ofNat 64 (4 * 6) → Filled tbl w (V / 4 * 4 + 4) k 0 s →
      s.getReg .x11 = BitVec.ofNat 64 11 → s.getReg .x13 = BitVec.ofNat 64 V → s.getReg .x14 = BitVec.ofNat 64 (w - 1) → s.getReg .x15 = BitVec.ofNat 64 (8 * w) →
      s.getReg .x16 = BitVec.ofNat 64 (k + 1) → s.getReg .x17 = BitVec.ofNat 64 (cell tbl k 64) →
      ∃ t n cyc, n ≤ 19 + 6 * rowN w V k ∧ cyc ≤ 19 + 6 * rowN w V k ∧ PSteps image Pc s n cyc t ∧
        t.pc = (if k < 10 then b + BitVec.ofNat 64 (4 * 6) else b + BitVec.ofNat 64 (4 * 46)) ∧ Filled tbl w (V / 4 * 4 + 4) (k + 1) 0 t ∧
        t.getReg .x16 = BitVec.ofNat 64 (k + 1 + 1) ∧ t.getReg .x17 = BitVec.ofNat 64 (cell tbl (k + 1) 64) ∧
        RegsPreserved [.x5, .x6, .x7, .x10, .x16, .x17, .x28, .x29, .x30, .x31] s t ∧ MemEqOutside [(tbl, tbl + 0x18000)] s t := by
    intro k s hk hpc hf h11 h13 h14 h15 h16 h17
    obtain ⟨t1, n1, c1, hn1, hc1, s1, p1, a28, a30, a10, a7, a29, a31, r1, m1⟩ := dpHead hc hPc s hpc ht hw hV hk h13 h14 h15 h16 h17
    have hle : rowN w V k ≤ V / 4 * 4 + 4 := by unfold rowN; omega
    obtain ⟨t2, s2, p2, f2, r2, m2⟩ := sum_run hc hPc h8 ht hw0 hw (N := V / 4 * 4 + 4) (by omega) hk hle (min ((k + 1) * (w - 1)) V / 4) 0 t1 (by unfold rowN; omega) p1
      (fun i hi y hy => (m1 _).trans (hf i hi y hy)) a7 a28 a30 a10 a31
    obtain ⟨t3, s3, p3, b17, b16, r3, m3⟩ := dpK_run hc hPc t2 p2
    rw [r2 .x16 (by decide), r1 .x16 (by decide), h16, show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, ofNat_add] at b16 p3
    rw [r2 .x11 (by decide), r1 .x11 (by decide), h11, ofNat_ult (by omega) (by omega)] at p3
    refine ⟨t3, _, _, ?_, ?_, (s1.trans s2).trans s3, ?_, fun i hi y hy => ?_, b16, b17.trans ((r2 _ (by decide)).trans a29),
      (r1.trans r2 (c := [.x5, .x6, .x7, .x10, .x16, .x17, .x28, .x29, .x30, .x31]) (by decide) (by decide)).trans r3 (fun _ h => h) (by decide),
      fun a ha => (m3 a).trans ((m2 a ha).trans (m1 a))⟩
    · unfold rowN; omega
    · unfold rowN; omega
    · rw [p3]
      exact if_congr (by rw [Bool.not_eq_true', decide_eq_false_iff_not]; omega) rfl rfl
    · rw [m3, f2 i hi y hy]
      by_cases e : i = k + 1 ∧ 64 + rowN w V k ≤ y
      · -- beyond the largest sum
        obtain ⟨rfl, hy'⟩ := e
        rw [if_neg (by omega), if_pos ⟨by omega, by omega⟩, cnt_zero w (k + 1) _ (by unfold rowN at hy'; omega)]
      · exact if_congr (by omega) rfl rfl
  intro c
  induction c with
  | zero =>
    intro k s hk hpc hf h11 h13 h14 h15 h16 h17
    obtain ⟨t, n, cyc, hn, hcyc, s1, p1, f1, -, -, r1, m1⟩ := row k s (by omega) hpc hf h11 h13 h14 h15 h16 h17
    obtain rfl : k = 10 := by omega
    exact ⟨t, n, cyc, hn, hcyc, s1, p1, f1, r1.mono (by decide), m1⟩
  | succ c ih =>
    intro k s hk hpc hf h11 h13 h14 h15 h16 h17
    obtain ⟨t, n, cyc, hn, hcyc, s1, p1, f1, g16, g17, r1, m1⟩ := row k s (by omega) hpc hf h11 h13 h14 h15 h16 h17
    rw [if_pos (by omega)] at p1
    obtain ⟨u, n', cyc', hn', hcyc', s2, p2, f2, r2, m2⟩ := ih (k + 1) t (by omega) p1 f1 ((r1 _ (by decide)).trans h11) ((r1 _ (by decide)).trans h13)
      ((r1 _ (by decide)).trans h14) ((r1 _ (by decide)).trans h15) g16 g17
    refine ⟨u, _, _, ?_, ?_, s1.trans s2, p2, f2, r1.trans r2 (by decide) (fun _ h => h), m1.trans m2⟩ <;> rw [rowsCost] <;> omega

theorem build_run_psteps {image : Image} {Pc : Word → Prop} {b : Word} (hc : CodeAt image b CODE_build_dp0_only)
    (hPc : ∀ i < CODE_build_dp0_only.length, Pc (b + BitVec.ofNat 64 (4 * i)))
    (s : MachineState) (hpc : s.pc = b) (l : Nat) (hl : l < 4)
    (hz : ∀ a : Word, dpA l ≤ a.toNat → a.toNat < dpA l + 0x18000 → s.getMem a = 0) (ha0 : s.getReg .x10 = BitVec.ofNat 64 (dpA l))
    (ha1 : s.getReg .x11 = 11#64) (ha2 : s.getReg .x12 = BitVec.ofNat 64 (htW l)) (ha3 : s.getReg .x13 = BitVec.ofNat 64 (htV l)) :
    ∃ t k cyc, k ≤ 21000 ∧ cyc ≤ 21000 ∧ PSteps image Pc s k cyc t ∧ Ret s t leafClob [(dpA l, dpA l + 0x18000)] ∧ DpInMem t (dpA l) (htW l) (htV l) := by
  obtain ⟨fw0, fw, fV, f8, fb, fc⟩ : 0 < htW l ∧ htW l ≤ 54 ∧ htV l ≤ 445 ∧ dpA l % 8 = 0 ∧ dpA l ≤ 0x28000 ∧ rowsCost (htW l) (htV l) 11 0 ≤ 20000 := by
    interval_cases l <;> decide
  generalize dpA l = tbl at *
  generalize htW l = w at *
  generalize htV l = V at *
  obtain ⟨t1, s1, p1, a14, a15, a16, a17, r1, a11, a13, m1⟩ := dpI_run hc hPc s hpc f8 fb fw0 fw ha0 ha2
  have f1 : Filled tbl w (V / 4 * 4 + 4) 0 0 t1 := fun i hi y hy => by
    have hz' := hz (BitVec.ofNat 64 (cell tbl i y))
    rw [bv_ofNat_toNat_of_lt (by unfold cell; omega)] at hz'
    rw [m1]
    by_cases e : i = 0 ∧ y = 64
    · obtain ⟨rfl, rfl⟩ := e
      rw [if_pos rfl, if_pos ⟨by omega, by omega⟩]; rfl
    · rw [if_neg (ofNat_ne (by unfold cell; omega) (by unfold cell; omega) (by unfold cell; omega)), hz' (by unfold cell; omega) (by unfold cell; omega)]
      by_cases e' : 64 ≤ y ∧ (i ≤ 0 ∨ i = 0 + 1 ∧ y < 64 + 0)
      · obtain rfl : i = 0 := by omega
        rw [if_pos e', cntW, if_neg (by omega)]; rfl
      · rw [if_neg e']; rfl
  obtain ⟨t2, n, cyc, hn, hcyc, s2, p2, f2, r2, m2⟩ := rows_run hc hPc f8 fb fw0 fw fV 10 0 t1 (by omega) p1 f1 (a11.trans ha1) (a13.trans ha3) a14 a15 a16 a17
  simp only [Nat.reduceAdd] at hn hcyc
  have s3 := PSteps.of_ret hc 46 rfl t2 p2 (p2 ▸ hPc 46 (by decide))
  have R := r1.trans r2 (fun _ h => h) (fun _ h => h)
  refine ⟨_, _, _, ?_, ?_, (s1.trans s2).trans s3, ⟨?_, fun r hr => MachineState.getReg_setPC.trans (R r hr), fun a ha => (m2 a ha).trans ?_⟩, fun k hk x hx => ?_⟩
  · omega
  · omega
  · change t2.getReg .x1 &&& ~~~1#64 = _
    rw [R .x1 (by decide)]
  · rw [m1, if_neg]
    rintro rfl
    have := ha _ List.mem_cons_self
    rw [bv_ofNat_toNat_of_lt (by unfold cell; omega)] at this
    unfold cell at this; simp only at this; omega
  · have h := f2 k hk (64 + x) (by omega)
    rw [if_pos ⟨by omega, by omega⟩, Nat.add_sub_cancel_left] at h
    rw [← h]
    exact congrArg t2.getMem (congrArg (BitVec.ofNat 64) (by unfold cell; omega))

theorem build_run {image : Image} {b : Word} (hc : CodeAt image b CODE_build_dp0_only) (s : MachineState) (hpc : s.pc = b) (l : Nat) (hl : l < 4)
    (hz : ∀ a : Word, dpA l ≤ a.toNat → a.toNat < dpA l + 0x18000 → s.getMem a = 0) (ha0 : s.getReg .x10 = BitVec.ofNat 64 (dpA l))
    (ha1 : s.getReg .x11 = 11#64) (ha2 : s.getReg .x12 = BitVec.ofNat 64 (htW l)) (ha3 : s.getReg .x13 = BitVec.ofNat 64 (htV l)) :
    ∃ t k cyc, k ≤ 21000 ∧ cyc ≤ 21000 ∧ Steps image s k cyc t ∧ Ret s t leafClob [(dpA l, dpA l + 0x18000)] ∧ DpInMem t (dpA l) (htW l) (htV l) :=
  let ⟨t, k, cyc, hk, hcyc, st, rt, dp⟩ := build_run_psteps (Pc := fun _ => True) hc (fun _ _ => trivial) s hpc l hl hz ha0 ha1 ha2 ha3
  ⟨t, k, cyc, hk, hcyc, st.toSteps, rt, dp⟩

/-! ### VerifyV (25w `CODE_build_dp0_onlyV` rows loop from `fusion`) -/

namespace V
open ShrincsGolfCandidate.S2769.Machine.VmSafe ShrincsGolfCandidate.S2769.Machine.NibbleTail
def Filled (tbl w N k n : Nat) (s : MachineState) : Prop := ∀ i ≤ 11, ∀ y < 64 + N,
  s.getMem (BitVec.ofNat 64 (cell tbl i y)) = if 64 ≤ y ∧ (i ≤ k ∨ i = k + 1 ∧ y < 64 + n) then BitVec.ofNat 64 (cntW w i (y - 64)) else 0#64

/-- The running sum before entry `n`. -/
def run (w k n : Nat) : Nat := if n = 0 then 0 else cntW w (k + 1) (n - 1)

theorem run_step {w : Nat} (hw : 0 < w) (k n : Nat) : BitVec.ofNat 64 (run w k n) + BitVec.ofNat 64 (cntW w k n) -
    (if w ≤ n then BitVec.ofNat 64 (cntW w k (n - w)) else 0#64) = BitVec.ofNat 64 (cntW w (k + 1) n) := by
  have h : run w k n + cntW w k n = cntW w (k + 1) n + if w ≤ n then cntW w k (n - w) else 0 := by
    rcases n with _ | n
    · rw [run, if_pos rfl, if_neg (by omega), cnt_first hw, Nat.zero_add, Nat.add_zero]
    · rw [cnt_step, run, if_neg (by omega)]; rfl
  rw [ofNat_add, h, show (if w ≤ n then BitVec.ofNat 64 (cntW w k (n - w)) else 0#64) = BitVec.ofNat 64 (if w ≤ n then cntW w k (n - w) else 0) by split_ifs <;> rfl,
    ← ofNat_add, BitVec.add_sub_cancel]

/-- What one entry does to the table. -/
theorem fill_step {tbl w N k n : Nat} (ht : tbl ≤ 0x28000) (hw0 : 0 < w) (hw : w ≤ 54) (hN : N ≤ 584) (hk : k ≤ 10) (hn : n < N) {s t : MachineState}
    (hf : Filled tbl w N k n s) {v : Word} (hv : v = BitVec.ofNat 64 (run w k n) + s.getMem (BitVec.ofNat 64 (cell tbl k (64 + n))) - s.getMem (BitVec.ofNat 64 (cell tbl k (64 + n - w))))
    (hm : ∀ a, t.getMem a = if a = BitVec.ofNat 64 (cell tbl (k + 1) (64 + n)) then v else s.getMem a) :
    v = BitVec.ofNat 64 (run w k (n + 1)) ∧ Filled tbl w N k (n + 1) t ∧ MemEqOutside [(tbl, tbl + 0x18000)] s t := by
  have hv' : v = BitVec.ofNat 64 (cntW w (k + 1) n) := by
    rw [hv, hf k (by omega) _ (by omega), hf k (by omega) _ (by omega), if_pos ⟨by omega, by omega⟩, Nat.add_sub_cancel_left, ← run_step hw0]
    congr 1
    by_cases h : w ≤ n
    · rw [if_pos h, if_pos ⟨by omega, by omega⟩, show 64 + n - w - 64 = n - w by omega]
    · rw [if_neg h, if_neg (by omega)]
  refine ⟨hv', fun i hi y hy => ?_, fun a ha => ?_⟩
  · rw [hm]
    by_cases e : i = k + 1 ∧ y = 64 + n
    · obtain ⟨rfl, rfl⟩ := e
      rw [if_pos rfl, if_pos ⟨by omega, by omega⟩, hv', Nat.add_sub_cancel_left]
    · rw [if_neg (ofNat_ne (by unfold cell; omega) (by unfold cell; omega) (by unfold cell; omega)), hf i hi y hy]
      exact if_congr (by omega) rfl rfl
  · rw [hm, if_neg]
    rintro rfl
    have := ha _ List.mem_cons_self
    rw [bv_ofNat_toNat_of_lt (by unfold cell; omega)] at this
    unfold cell at this; simp only at this; omega

def sumClob : List Reg := [.x5, .x6, .x7, .x10, .x17, .x30]

section
variable {image : Image} {P : Word → Prop} {b : Word} (hc : CodeAt image b CODE_build_dp0_onlyV)
  (hP : ∀ i < CODE_build_dp0_onlyV.length, P (b + BitVec.ofNat 64 (4 * i)))
  {tbl w N k : Nat} (h8 : tbl % 8 = 0) (ht : tbl ≤ 0x28000) (hw0 : 0 < w) (hw : w ≤ 54)
  (hN : N ≤ 584) (hk : k ≤ 10)
include hc hP h8 ht hw0 hw hN hk

/-- The sliding window advances by one entry. -/
theorem cell_run {M : Nat} (hMN : M ≤ N) (n : Nat) (hn : n + 1 ≤ M) (s : MachineState) (hpc : s.pc = b + BitVec.ofNat 64 (4 * 12)) (hf : Filled tbl w N k n s)
    (h7 : s.getReg .x7 = BitVec.ofNat 64 (run w k n)) (h28 : s.getReg .x17 = BitVec.ofNat 64 (cell tbl k (64 + n)))
    (h30 : s.getReg .x30 = BitVec.ofNat 64 (cell tbl k (64 + n - w))) (h10 : s.getReg .x10 = BitVec.ofNat 64 (cell tbl (k + 1) (64 + n)))
    (h31 : s.getReg .x31 = BitVec.ofNat 64 (cell tbl k (64 + M))) :
    ∃ t, PSteps image P s 9 9 t ∧ t.pc = (if n + 1 < M then b + BitVec.ofNat 64 (4 * 12) else b + BitVec.ofNat 64 (4 * 21)) ∧ Filled tbl w N k (n + 1) t ∧
      t.getReg .x7 = BitVec.ofNat 64 (run w k (n + 1)) ∧ t.getReg .x17 = BitVec.ofNat 64 (cell tbl k (64 + (n + 1))) ∧
      t.getReg .x30 = BitVec.ofNat 64 (cell tbl k (64 + (n + 1) - w)) ∧ t.getReg .x10 = BitVec.ofNat 64 (cell tbl (k + 1) (64 + (n + 1))) ∧
      RegsPreserved sumClob s t ∧ MemEqOutside [(tbl, tbl + 0x18000)] s t := by
  have bP : cell tbl k (64 + n) % 8 = 0 ∧ cell tbl k (64 + n) + 32 ≤ VM_LO := by unfold cell VM_LO; omega
  have bQ : cell tbl k (64 + n - w) % 8 = 0 ∧ cell tbl k (64 + n - w) + 32 ≤ VM_LO := by unfold cell VM_LO; omega
  have bR : cell tbl (k + 1) (64 + n) % 8 = 0 ∧ cell tbl (k + 1) (64 + n) + 32 ≤ VM_LO := by unfold cell VM_LO; omega
  have aP : ∀ j, cell tbl k (64 + n) + 8 * j = cell tbl k (64 + (n + j)) := fun j => by unfold cell; omega
  have aQ : ∀ j, cell tbl k (64 + n - w) + 8 * j = cell tbl k (64 + (n + j) - w) := fun j => by unfold cell; omega
  have aR : ∀ j, cell tbl (k + 1) (64 + n) + 8 * j = cell tbl (k + 1) (64 + (n + j)) := fun j => by unfold cell; omega
  obtain ⟨t0, s0, p0, v0, r0, m0⟩ := elem0 hc hP s hpc h28 h30 h10 bP bQ bR
  rw [aR 0] at m0
  obtain ⟨e0, f0, o0⟩ := fill_step ht hw0 hw hN hk (by omega) hf (by rw [h7, aP 0, aQ 0]; rfl) m0
  obtain ⟨t4, s4, p4, w10, w28, w30, r4, m4⟩ := dpS_run hc hP t0 p0
  rw [r0 .x17 (by decide), h28, show (8#64 : Word) = BitVec.ofNat 64 (8 * 1) from rfl, ofNat_add, aP 1] at w28 p4
  rw [r0 .x31 (by decide), h31, ofNat_ult (by unfold cell; omega) (by unfold cell; omega)] at p4
  rw [r0 .x30 (by decide), h30, show (8#64 : Word) = BitVec.ofNat 64 (8 * 1) from rfl, ofNat_add, aQ 1] at w30
  rw [r0 .x10 (by decide), h10, show (8#64 : Word) = BitVec.ofNat 64 (8 * 1) from rfl, ofNat_add, aR 1] at w10
  refine ⟨t4, s0.trans s4, ?_, fun i hi y hy => (m4 _).trans (f0 i hi y hy), (r4 _ (by decide)).trans (v0.trans e0), w28, w30, w10,
    r0.trans r4 (by decide) (by decide), fun a ha => (m4 a).trans (o0 a ha)⟩
  rw [p4]
  exact if_congr (by rw [decide_eq_true_eq]; unfold cell; omega) rfl rfl

/-- One row: `M = n + (c + 1)` entries. -/
theorem sum_run {M : Nat} (hMN : M ≤ N) : ∀ (c n : Nat) (s : MachineState), n + (c + 1) = M → s.pc = b + BitVec.ofNat 64 (4 * 12) → Filled tbl w N k n s →
    s.getReg .x7 = BitVec.ofNat 64 (run w k n) → s.getReg .x17 = BitVec.ofNat 64 (cell tbl k (64 + n)) →
    s.getReg .x30 = BitVec.ofNat 64 (cell tbl k (64 + n - w)) → s.getReg .x10 = BitVec.ofNat 64 (cell tbl (k + 1) (64 + n)) →
    s.getReg .x31 = BitVec.ofNat 64 (cell tbl k (64 + M)) →
    ∃ t, PSteps image P s (9 * (c + 1)) (9 * (c + 1)) t ∧ t.pc = b + BitVec.ofNat 64 (4 * 21) ∧ Filled tbl w N k M t ∧ t.getReg .x10 = BitVec.ofNat 64 (cell tbl (k + 1) (64 + M)) ∧
      RegsPreserved sumClob s t ∧ MemEqOutside [(tbl, tbl + 0x18000)] s t := by
  intro c
  induction c with
  | zero =>
    intro n s hM hpc hf h7 h28 h30 h10 h31
    obtain ⟨t, s1, p1, f1, -, -, -, g10, r1, m1⟩ := cell_run hc hP h8 ht hw0 hw hN hk hMN n (by omega) s hpc hf h7 h28 h30 h10 h31
    rw [if_neg (by omega)] at p1
    exact ⟨t, s1, p1, (show n + 1 = M by omega) ▸ f1, (show n + 1 = M by omega) ▸ g10, r1, m1⟩
  | succ c ih =>
    intro n s hM hpc hf h7 h28 h30 h10 h31
    obtain ⟨t, s1, p1, f1, g7, g28, g30, g10, r1, m1⟩ := cell_run hc hP h8 ht hw0 hw hN hk hMN n (by omega) s hpc hf h7 h28 h30 h10 h31
    rw [if_pos (by omega)] at p1
    obtain ⟨u, s2, p2, f2, u10, r2, m2⟩ := ih (n + 1) t (by omega) p1 f1 g7 g28 g30 g10 ((r1 _ (by decide)).trans h31)
    exact ⟨u, (s1.trans s2).of_eq (by omega) (by omega), p2, f2, u10, r1.trans r2 (fun _ h => h) (fun _ h => h), m1.trans m2⟩
end

/-- Cycles of the rows `k + 1, ..., k + c`. -/
def rowsCost (w : Nat) : Nat → Nat → Nat
  | 0, _ => 0
  | c + 1, k => 8 + 9 * rowN w (k + 1) + rowsCost w c (k + 1)

/-- The row loop. -/
theorem rows_run {image : Image} {P : Word → Prop} {b : Word} (hc : CodeAt image b CODE_build_dp0_onlyV)
    (hP : ∀ i < CODE_build_dp0_onlyV.length, P (b + BitVec.ofNat 64 (4 * i))) {tbl w : Nat} (h8 : tbl % 8 = 0) (ht : tbl ≤ 0x28000) (hw0 : 0 < w)
    (hw : w ≤ 54) : ∀ (c k : Nat) (s : MachineState), k + c = 10 → s.pc = b + BitVec.ofNat 64 (4 * 7) → Filled tbl w (rowN w 11) k 0 s →
    s.getReg .x11 = BitVec.ofNat 64 11 → s.getReg .x12 = 8192#64 → s.getReg .x13 = BitVec.ofNat 64 (8 * rowN w k) → s.getReg .x14 = BitVec.ofNat 64 (8 * (w - 1)) → s.getReg .x15 = BitVec.ofNat 64 (8 * w) →
    s.getReg .x16 = BitVec.ofNat 64 (k + 1) → s.getReg .x17 = BitVec.ofNat 64 (cell tbl k 64) →
    ∃ t n cyc, n ≤ rowsCost w (c + 1) k ∧ cyc ≤ rowsCost w (c + 1) k ∧ PSteps image P s n cyc t ∧ t.pc = b + BitVec.ofNat 64 (4 * 24) ∧
      Filled tbl w (rowN w 11) 11 0 t ∧ RegsPreserved leafClob s t ∧ MemEqOutside [(tbl, tbl + 0x18000)] s t ∧
      t.getReg .x11 = BitVec.ofNat 64 11 ∧ t.getReg .x17 = BitVec.ofNat 64 (cell tbl 11 64) := by
  have row : ∀ (k : Nat) (s : MachineState), k ≤ 10 → s.pc = b + BitVec.ofNat 64 (4 * 7) → Filled tbl w (rowN w 11) k 0 s →
      s.getReg .x11 = BitVec.ofNat 64 11 → s.getReg .x12 = 8192#64 → s.getReg .x13 = BitVec.ofNat 64 (8 * rowN w k) → s.getReg .x14 = BitVec.ofNat 64 (8 * (w - 1)) → s.getReg .x15 = BitVec.ofNat 64 (8 * w) →
      s.getReg .x16 = BitVec.ofNat 64 (k + 1) → s.getReg .x17 = BitVec.ofNat 64 (cell tbl k 64) →
      ∃ t n cyc, n ≤ 8 + 9 * rowN w (k + 1) ∧ cyc ≤ 8 + 9 * rowN w (k + 1) ∧ PSteps image P s n cyc t ∧
        t.pc = (if k < 10 then b + BitVec.ofNat 64 (4 * 7) else b + BitVec.ofNat 64 (4 * 24)) ∧ Filled tbl w (rowN w 11) (k + 1) 0 t ∧
        t.getReg .x13 = BitVec.ofNat 64 (8 * rowN w (k + 1)) ∧ t.getReg .x16 = BitVec.ofNat 64 (k + 1 + 1) ∧ t.getReg .x17 = BitVec.ofNat 64 (cell tbl (k + 1) 64) ∧
        RegsPreserved [.x5, .x6, .x7, .x10, .x13, .x16, .x17, .x28, .x29, .x30, .x31] s t ∧ MemEqOutside [(tbl, tbl + 0x18000)] s t := by
    intro k s hk hpc hf h11 h12 h13 h14 h15 h16 h17
    obtain ⟨t1, s1, p1, a28, a30, a10, a7, a31, a13, r1, m1⟩ := dpHead hc hP s hpc ht hw hk h12 h13 h14 h15 h17
    have hle : rowN w (k + 1) ≤ rowN w 11 := by
      unfold rowN
      exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (by omega)) _
    have hb : rowN w 11 ≤ 584 := by unfold rowN; omega
    obtain ⟨t2, s2, p2, f2, x10, r2, m2⟩ := sum_run hc hP h8 ht hw0 hw (N := rowN w 11) hb hk hle ((k + 1) * (w - 1)) 0 t1 (by unfold rowN; omega) p1
      (fun i hi y hy => (m1 _).trans (hf i hi y hy)) a7 a28 a30 a10 a31
    obtain ⟨t3, s3, p3, b17, b16, r3, m3⟩ := dpK_run hc hP t2 p2
    rw [r2 .x16 (by decide), r1 .x16 (by decide), h16, show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, ofNat_add] at b16 p3
    rw [r2 .x11 (by decide), r1 .x11 (by decide), h11, ofNat_ult (by omega) (by omega)] at p3
    have next : t3.getReg .x17 = BitVec.ofNat 64 (cell tbl (k + 1) 64) := by
      rw [b17, x10, (r2 .x13 (by decide)).trans a13, bv_ofNat_sub (by unfold cell; omega) (by unfold cell; omega)]
      exact congrArg (BitVec.ofNat 64) (by unfold cell; omega)
    refine ⟨t3, _, _, ?_, ?_, (s1.trans s2).trans s3, ?_, fun i hi y hy => ?_, (r3 .x13 (by decide)).trans ((r2 .x13 (by decide)).trans a13), b16, next,
      (r1.trans r2 (c := [.x5, .x6, .x7, .x10, .x13, .x16, .x17, .x28, .x29, .x30, .x31]) (by decide) (by decide)).trans r3 (fun _ h => h) (by decide),
      fun a ha => (m3 a).trans ((m2 a ha).trans (m1 a))⟩
    · unfold rowN; omega
    · unfold rowN; omega
    · rw [p3]
      exact if_congr (by rw [Bool.not_eq_true', decide_eq_false_iff_not]; omega) rfl rfl
    · rw [m3, f2 i hi y hy]
      by_cases e : i = k + 1 ∧ 64 + rowN w (k + 1) ≤ y
      · -- beyond the largest sum
        obtain ⟨rfl, hy'⟩ := e
        rw [if_neg (by omega), if_pos ⟨by omega, by omega⟩, cnt_zero w (k + 1) _ (by unfold rowN at hy'; omega)]
      · exact if_congr (by omega) rfl rfl
  intro c
  induction c with
  | zero =>
    intro k s hk hpc hf h11 h12 h13 h14 h15 h16 h17
    obtain ⟨t, n, cyc, hn, hcyc, s1, p1, f1, -, -, g17, r1, m1⟩ := row k s (by omega) hpc hf h11 h12 h13 h14 h15 h16 h17
    obtain rfl : k = 10 := by omega
    exact ⟨t, n, cyc, hn, hcyc, s1, p1, f1, r1.mono (by decide), m1, (r1 _ (by decide)).trans h11, g17⟩
  | succ c ih =>
    intro k s hk hpc hf h11 h12 h13 h14 h15 h16 h17
    obtain ⟨t, n, cyc, hn, hcyc, s1, p1, f1, g13, g16, g17, r1, m1⟩ := row k s (by omega) hpc hf h11 h12 h13 h14 h15 h16 h17
    rw [if_pos (by omega)] at p1
    obtain ⟨u, n', cyc', hn', hcyc', s2, p2, f2, r2, m2, x2⟩ := ih (k + 1) t (by omega) p1 f1 ((r1 _ (by decide)).trans h11) ((r1 _ (by decide)).trans h12) g13
      ((r1 _ (by decide)).trans h14) ((r1 _ (by decide)).trans h15) g16 g17
    refine ⟨u, _, _, ?_, ?_, s1.trans s2, p2, f2, r1.trans r2 (by decide) (fun _ h => h), m1.trans m2, x2⟩ <;> rw [rowsCost] <;> omega

theorem build_run_psteps {image : Image} {P : Word → Prop} {b : Word} (hc : CodeAt image b CODE_build_dp0_onlyV)
    (hP : ∀ i < CODE_build_dp0_onlyV.length, P (b + BitVec.ofNat 64 (4 * i))) (s : MachineState) (hpc : s.pc = b) (l : Nat) (hl : l < 4)
    (hz : ∀ a : Word, dpA l ≤ a.toNat → a.toNat < dpA l + 0x18000 → s.getMem a = 0) (ha0 : s.getReg .x10 = BitVec.ofNat 64 (dpA l))
    (ha1 : s.getReg .x11 = 11#64) (ha2 : s.getReg .x12 = BitVec.ofNat 64 (htW l))
    (D : Nat) (hD : rowsCost (htW l) 11 0 + 8 ≤ D) :
    ∃ t k cyc, k ≤ D ∧ cyc ≤ D ∧ PSteps image P s k cyc t ∧ Ret s t leafClob [(dpA l, dpA l + 0x18000)] ∧ DpInMem t (dpA l) (htW l) (htV l) ∧
      t.getReg .x11 = 11#64 ∧ t.getReg .x17 = BitVec.ofNat 64 (cell (dpA l) 11 64) := by
  obtain ⟨fw0, fw, fV, f8, fb⟩ : 0 < htW l ∧ htW l ≤ 54 ∧ htV l < rowN (htW l) 11 ∧ dpA l % 8 = 0 ∧ dpA l ≤ 0x28000 := by
    interval_cases l <;> decide
  generalize dpA l = tbl at *
  generalize htW l = w at *
  generalize htV l = V at *
  obtain ⟨t1, s1, p1, a14, a15, a16, a17, r1, a11, a12, a13, m1⟩ := dpI_run hc hP s hpc f8 fb fw0 fw ha0 ha2
  have hN : rowN w 11 ≤ 584 := by unfold rowN; omega
  have f1 : Filled tbl w (rowN w 11) 0 0 t1 := fun i hi y hy => by
    have hz' := hz (BitVec.ofNat 64 (cell tbl i y))
    rw [bv_ofNat_toNat_of_lt (by unfold cell; omega)] at hz'
    rw [m1]
    by_cases e : i = 0 ∧ y = 64
    · obtain ⟨rfl, rfl⟩ := e
      rw [if_pos rfl, if_pos ⟨by omega, by omega⟩]; rfl
    · rw [if_neg (ofNat_ne (by unfold cell; omega) (by unfold cell; omega) (by unfold cell; omega)), hz' (by unfold cell; omega) (by unfold cell; omega)]
      by_cases e' : 64 ≤ y ∧ (i ≤ 0 ∨ i = 0 + 1 ∧ y < 64 + 0)
      · obtain rfl : i = 0 := by omega
        rw [if_pos e', cntW, if_neg (by omega)]; rfl
      · rw [if_neg e']; rfl
  obtain ⟨t2, n, cyc, hn, hcyc, s2, p2, f2, r2, m2, x2, x17⟩ := rows_run hc hP f8 fb fw0 fw 10 0 t1 (by omega) p1 f1 (a11.trans ha1) a12 (by simpa [rowN] using a13) a14 a15 a16 a17
  simp only [Nat.reduceAdd] at hn hcyc
  have s3 := PSteps.of_ret (P := P) hc 24 rfl t2 p2 (by rw [p2]; exact hP 24 (by decide))
  have R := r1.trans r2 (fun _ h => h) (fun _ h => h)
  refine ⟨_, _, _, ?_, ?_, (s1.trans s2).trans s3, ⟨?_, fun r hr => MachineState.getReg_setPC.trans (R r hr), fun a ha => (m2 a ha).trans ?_⟩, fun k hk x hx => ?_, MachineState.getReg_setPC.trans x2, MachineState.getReg_setPC.trans x17⟩
  · omega
  · omega
  · change t2.getReg .x1 &&& ~~~1#64 = _
    rw [R .x1 (by decide)]
  · rw [m1, if_neg]
    rintro rfl
    have := ha _ List.mem_cons_self
    rw [bv_ofNat_toNat_of_lt (by unfold cell; omega)] at this
    unfold cell at this; simp only at this; omega
  · have h := f2 k hk (64 + x) (by omega)
    rw [if_pos ⟨by omega, by omega⟩, Nat.add_sub_cancel_left] at h
    rw [← h]
    exact congrArg t2.getMem (congrArg (BitVec.ofNat 64) (by unfold cell; omega))

theorem build_run {image : Image} {b : Word} (hc : CodeAt image b CODE_build_dp0_onlyV) (s : MachineState) (hpc : s.pc = b) (l : Nat) (hl : l < 4)
    (hz : ∀ a : Word, dpA l ≤ a.toNat → a.toNat < dpA l + 0x18000 → s.getMem a = 0) (ha0 : s.getReg .x10 = BitVec.ofNat 64 (dpA l))
    (ha1 : s.getReg .x11 = 11#64) (ha2 : s.getReg .x12 = BitVec.ofNat 64 (htW l))
    (D : Nat) (hD : rowsCost (htW l) 11 0 + 8 ≤ D) :
    ∃ t k cyc, k ≤ D ∧ cyc ≤ D ∧ Steps image s k cyc t ∧ Ret s t leafClob [(dpA l, dpA l + 0x18000)] ∧ DpInMem t (dpA l) (htW l) (htV l) ∧
      t.getReg .x11 = 11#64 ∧ t.getReg .x17 = BitVec.ofNat 64 (cell (dpA l) 11 64) := by
  obtain ⟨t, k, cyc, hk, hc', st, rest⟩ := build_run_psteps (P := fun _ => True) hc (fun _ _ => trivial) s hpc l hl hz ha0 ha1 ha2 D hD
  exact ⟨t, k, cyc, hk, hc', st.toSteps, rest⟩

end V

abbrev rowsCostV := V.rowsCost
abbrev build_runV := @V.build_run

end ShrincsGolfCandidate.S2769.Machine.WDp
