import ShrincsGolfCandidate.Match.Machine.WotsDpMath

/-! # Lane W: `unrank_half` -/

namespace ShrincsGolfCandidate.S2769.Machine.WDp

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.WotsCode ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs

set_option maxRecDepth 8000

private def uhI : List (BitVec 32) := CODE_unrank_half.take 1
private def uhA : List (BitVec 32) := (CODE_unrank_half.drop 1).take 2
private def uhB : List (BitVec 32) := (CODE_unrank_half.drop 3).take 2
private def uhC : List (BitVec 32) := (CODE_unrank_half.drop 5).take 3
private def uhD : List (BitVec 32) := (CODE_unrank_half.drop 8).take 6
shrincs_block uhIs := symRun {} uhI 0x1000#64 30
shrincs_block uhAs := symRun {} uhA 0x1000#64 30
shrincs_block uhBs := symRun {} uhB 0x1000#64 30
shrincs_block uhCs := symRun {} uhC 0x1000#64 30
shrincs_block uhDs := symRun {} uhD 0x1000#64 30
private theorem uhIi : allPcIndep uhI = true := rfl
private theorem uhAi : allPcIndep uhA = true := rfl
private theorem uhBi : allPcIndep uhB = true := rfl
private theorem uhCi : allPcIndep uhC = true := rfl
private theorem uhDi : allPcIndep uhD = true := rfl

section
variable {image : Image} {b : Word} (hc : CodeAt image b CODE_unrank_half) (s : MachineState)
include hc

theorem uhI_run (hpc : s.pc = b) : ∃ t, Steps image s 1 1 t ∧ t.pc = b + BitVec.ofNat 64 (4 * 1) ∧ t.getReg .x7 = 8192#64 ∧
    RegsPreserved [.x7] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have h := symRun_reloc uhIs uhIi (by have h := CodeAt.sub hc 0 1 (by decide); rwa [show b + BitVec.ofNat 64 (4 * 0) = b from BitVec.add_zero b] at h) s hpc
    (by simp [Result.obligs, uhIs.res, Oblig.all])
  exact ⟨_, h, bv_reloc_eq b _ _ rfl, rfl, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩

theorem uhA_run (hpc : s.pc = b + BitVec.ofNat 64 (4 * 1)) : ∃ t, Steps image s 2 2 t ∧ t.pc = b + BitVec.ofNat 64 (4 * 3) ∧
    t.getReg .x11 = s.getReg .x11 - s.getReg .x7 ∧ t.getReg .x28 = s.getReg .x11 - s.getReg .x7 ∧
    RegsPreserved [.x11, .x28] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have h := symRun_reloc uhAs uhAi (CodeAt.sub hc 1 2 (by decide)) s hpc (by simp [Result.obligs, uhAs.res, Oblig.all])
  exact ⟨_, h, bv_reloc_off b _ _ _ (by simp [uhAs.res, E.eval]), rfl, rfl, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩

theorem uhB_run (hpc : s.pc = b + BitVec.ofNat 64 (4 * 3)) (hv : accessValid (s.getReg .x11) 8 = true) : ∃ t, Steps image s 2 2 t ∧
    t.pc = (if (s.getReg .x10).ult (s.getMem (s.getReg .x11)) = true then b + BitVec.ofNat 64 (4 * 8) else b + BitVec.ofNat 64 (4 * 5)) ∧
    t.getReg .x5 = s.getMem (s.getReg .x11) ∧ RegsPreserved [.x5] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have h := symRun_reloc uhBs uhBi (CodeAt.sub hc 3 2 (by decide)) s hpc
    (by simpa [Result.obligs, uhBs.res, Oblig.all, Oblig.holds, Addr.eval, E.eval] using hv)
  refine ⟨_, h, ?_, rfl, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
  exact br_pc (x := 4116#64) (y := 4104#64) rfl (by decide) (by decide)

theorem uhC_run (hpc : s.pc = b + BitVec.ofNat 64 (4 * 5)) : ∃ t, Steps image s 3 3 t ∧ t.pc = b + BitVec.ofNat 64 (4 * 3) ∧
    t.getReg .x10 = s.getReg .x10 - s.getReg .x5 ∧ t.getReg .x11 = s.getReg .x11 - 8#64 ∧
    RegsPreserved [.x10, .x11] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have h := symRun_reloc uhCs uhCi (CodeAt.sub hc 5 3 (by decide)) s hpc (by simp [Result.obligs, uhCs.res, Oblig.all])
  refine ⟨_, h, bv_reloc_off b _ _ _ (by simp [uhCs.res, E.eval]), rfl, sub_imm _ _ 18446744073709551608#64 (by decide), SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩

theorem uhD_run (hpc : s.pc = b + BitVec.ofNat 64 (4 * 8)) (hv : accessValid (s.getReg .x13) 8 = true) : ∃ t, Steps image s 6 6 t ∧
    t.pc = (if (s.getReg .x14 - 1#64 != 0#64) = true then b + BitVec.ofNat 64 (4 * 1) else b + BitVec.ofNat 64 (4 * 14)) ∧
    t.getReg .x13 = s.getReg .x13 + 8#64 ∧ t.getReg .x14 = s.getReg .x14 - 1#64 ∧
    RegsPreserved [.x6, .x13, .x14] s t ∧
    ∀ a, t.getMem a = if a = s.getReg .x13 then (s.getReg .x28 - s.getReg .x11) >>> 3 else s.getMem a := by
  have h := symRun_reloc uhDs uhDi (CodeAt.sub hc 8 6 (by decide)) s hpc
    (by simpa [Result.obligs, uhDs.res, Oblig.all, Oblig.holds, Addr.eval, E.eval] using hv)
  refine ⟨_, h, ?_, rfl, ?_, SymState.regsPreserved rfl s _, fun a => ?_⟩
  · exact br_pc (x := 4068#64) (y := 4120#64) (congrArg (· != 0#64) (sub_imm (s.getReg .x14) 1#64 18446744073709551615#64 (by decide))) (by decide) (by decide)
  · exact sub_imm _ _ 18446744073709551615#64 (by decide)
  · simp only [SymState.toState_getMem, uhDs.res, memEval, Addr.eval, E.eval, BinOp.eval, BitVec.add_zero]
    rfl
end

/-- The scan for one digit. -/
theorem scan_run {image : Image} {b : Word} (hc : CodeAt image b CODE_unrank_half) {tbl w V k sm : Nat} (hw : w ≤ 54) (hk : k ≤ 10) (hsm : sm ≤ V)
    (hV : V ≤ 445) (ht8 : tbl % 8 = 0) (htb : tbl ≤ 0x28000) : ∀ (fuel d r : Nat) (s : MachineState), s.pc = b + BitVec.ofNat 64 (4 * 3) →
    DpInMem s tbl w V → r < ∑ j ∈ Finset.range fuel, dc w k sm (d + j) → r < 2 ^ 64 →
    s.getReg .x10 = BitVec.ofNat 64 r → s.getReg .x11 = BitVec.ofNat 64 (ent tbl k (sm - d)) →
    ∃ t, Steps image s (5 * ((find (dc w k sm) fuel d r).1 - d) + 2) (5 * ((find (dc w k sm) fuel d r).1 - d) + 2) t ∧
      t.pc = b + BitVec.ofNat 64 (4 * 8) ∧ t.getReg .x10 = BitVec.ofNat 64 (find (dc w k sm) fuel d r).2 ∧
      t.getReg .x11 = BitVec.ofNat 64 (ent tbl k (sm - (find (dc w k sm) fuel d r).1)) ∧
      RegsPreserved [.x5, .x10, .x11] s t ∧ ∀ a, t.getMem a = s.getMem a
  | 0, _, _, _, _, _, hr, _, _, _ => by simp at hr
  | fuel + 1, d, r, s, hpc, hdp, hr, hr64, h10, h11 => by
    have hd := dc_le hr
    have he : 8 ≤ ent tbl k (sm - d) ∧ ent tbl k (sm - d) < 2 ^ 24 - 8 ∧ ent tbl k (sm - d) % 8 = 0 := by unfold ent; omega
    obtain ⟨t1, s1, p1, v1, r1, m1⟩ := uhB_run hc s hpc (by
      rw [h11]; exact accessValid_of_nat _ 8 (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega) (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega))
    have hmem : s.getMem (s.getReg .x11) = BitVec.ofNat 64 (dc w k sm d) := by
      rw [h11, dc, if_pos hd]; exact hdp k (by omega) (sm - d) (by omega)
    have hlt : dc w k sm d < 2 ^ 64 := by rw [dc, if_pos hd]; exact cnt_lt64 hw (by omega) _
    rw [hmem, h10, BitVec.ult, bv_ofNat_toNat_of_lt hr64, bv_ofNat_toNat_of_lt hlt] at p1
    simp only [decide_eq_true_eq] at p1
    rw [find]
    by_cases hlt' : r < dc w k sm d
    · rw [if_pos hlt'] at p1 ⊢
      exact ⟨t1, s1.of_eq (by simp) (by simp), p1, (r1 _ (by decide)).trans h10, (r1 _ (by decide)).trans h11, r1.mono (by decide), m1⟩
    · rw [if_neg hlt'] at p1 ⊢
      have hr' := sum_shift hr hlt'
      have hd' := dc_le hr'
      obtain ⟨t2, s2, p2, v10, v11, r2, m2⟩ := uhC_run hc t1 p1
      have hf := find_spec (dc w k sm) fuel (d + 1) _ hr'
      obtain ⟨t3, s3, p3, w10, w11, r3, m3⟩ := scan_run hc hw hk hsm hV ht8 htb fuel (d + 1) (r - dc w k sm d) t2 p2
        (fun i hi x hx => by rw [m2, m1]; exact hdp i hi x hx) hr' (by omega)
        (by rw [v10, r1 .x10 (by decide), h10, v1, hmem, bv_ofNat_sub (by omega) hr64])
        (by rw [v11, r1 .x11 (by decide), h11, show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_sub (by omega) (by omega)]
            congr 1; unfold ent; omega)
      refine ⟨t3, ((s1.trans s2).trans s3).of_eq (by omega) (by omega), p3, w10, w11, ?_, fun a => by rw [m3, m2, m1]⟩
      exact ((r1.trans r2 (c := [.x5, .x10, .x11]) (by decide) (by decide)).trans r3 (by decide) (by decide))

def halfClob : List Reg := [.x5, .x6, .x10, .x11, .x13, .x14, .x28]

/-- The digit loop. -/
theorem digits_run {image : Image} {b : Word} (hc : CodeAt image b CODE_unrank_half) {tbl w V : Nat} (hw : w ≤ 54)
    (hV : V ≤ 445) (ht8 : tbl % 8 = 0) (htb : tbl ≤ 0x28000) (htl : 0x10000 ≤ tbl) : ∀ (k sm r p : Nat) (s : MachineState), s.pc = b + BitVec.ofNat 64 (4 * 1) →
    k ≤ 10 → sm ≤ V → DpInMem s tbl w V → r < cntW w (k + 1) sm → p % 8 = 0 → p + 8 * (k + 1) ≤ 0x10000 → s.getReg .x7 = 8192#64 →
    s.getReg .x10 = BitVec.ofNat 64 r → s.getReg .x11 = BitVec.ofNat 64 (ent tbl (k + 1) sm) → s.getReg .x13 = BitVec.ofNat 64 p →
    s.getReg .x14 = BitVec.ofNat 64 (k + 1) →
    ∃ t, Steps image s (10 * (k + 1) + 5 * sm) (10 * (k + 1) + 5 * sm) t ∧ t.pc = b + BitVec.ofNat 64 (4 * 14) ∧
      t.getReg .x13 = BitVec.ofNat 64 (p + 8 * (k + 1)) ∧ RegsPreserved halfClob s t ∧ MemEqOutside [(p, p + 8 * (k + 1))] s t ∧
      ∀ i < k + 1, t.getMem (BitVec.ofNat 64 (p + 8 * i)) = BitVec.ofNat 64 ((unrankHalf w (k + 1) sm r).getD i 0) := by
  intro k
  -- one digit
  have key : ∀ (k sm r p : Nat) (s : MachineState), s.pc = b + BitVec.ofNat 64 (4 * 1) →
      k ≤ 10 → sm ≤ V → DpInMem s tbl w V → r < cntW w (k + 1) sm → p % 8 = 0 → p + 8 * (k + 1) ≤ 0x10000 → s.getReg .x7 = 8192#64 →
      s.getReg .x10 = BitVec.ofNat 64 r → s.getReg .x11 = BitVec.ofNat 64 (ent tbl (k + 1) sm) → s.getReg .x13 = BitVec.ofNat 64 p →
      s.getReg .x14 = BitVec.ofNat 64 (k + 1) →
      let x := digFind w k sm w 0 r
      x.1 ≤ sm ∧ x.2 < cntW w k (sm - x.1) ∧ ∃ t, Steps image s (10 + 5 * x.1) (10 + 5 * x.1) t ∧
        t.pc = (if k = 0 then b + BitVec.ofNat 64 (4 * 14) else b + BitVec.ofNat 64 (4 * 1)) ∧ t.getReg .x10 = BitVec.ofNat 64 x.2 ∧
        t.getReg .x11 = BitVec.ofNat 64 (ent tbl k (sm - x.1)) ∧ t.getReg .x13 = BitVec.ofNat 64 (p + 8) ∧ t.getReg .x14 = BitVec.ofNat 64 k ∧
        RegsPreserved halfClob s t ∧ ∀ a, t.getMem a = if a = BitVec.ofNat 64 p then BitVec.ofNat 64 x.1 else s.getMem a := by
    intro k sm r p s hpc hk hsm hdp hr hp hpe h7 h10 h11 h13 h14 x
    have hxe : x = find (dc w k sm) w 0 r := digFind_eq ..
    have hr' : r < ∑ j ∈ Finset.range w, dc w k sm (0 + j) := by simp only [Nat.zero_add]; exact hr
    obtain ⟨-, -, f3, -⟩ := find_spec _ _ _ _ hr'
    rw [← hxe] at f3
    have hx1 : x.1 ≤ sm := by by_contra h; rw [dc, if_neg h] at f3; omega
    rw [dc, if_pos hx1] at f3
    obtain ⟨t1, s1, p1, a11, a28, r1, m1⟩ := uhA_run hc s hpc
    have e1 : s.getReg .x11 - s.getReg .x7 = BitVec.ofNat 64 (ent tbl k sm) := by
      rw [h11, h7, show (8192#64 : Word) = BitVec.ofNat 64 8192 from rfl, bv_ofNat_sub (by unfold ent; omega) (by unfold ent; omega)]
      exact congrArg (BitVec.ofNat 64) (by unfold ent; omega)
    rw [e1] at a11 a28
    obtain ⟨t2, s2, p2, b10, b11, r2, m2⟩ := scan_run hc hw hk hsm hV ht8 htb w 0 r t1 p1 (fun i hi x hx => by rw [m1]; exact hdp i hi x hx) hr'
      (hr.trans (cnt_lt64 hw (by omega) _)) ((r1 _ (by decide)).trans h10) a11
    rw [← hxe] at s2 b10 b11
    obtain ⟨t3, s3, p3, c13, c14, r3, m3⟩ := uhD_run hc t2 p2 (by
      rw [r2 .x13 (by decide), r1 .x13 (by decide), h13]; exact valid8 hp (by unfold MEMORY_BYTES; omega))
    rw [r2 .x14 (by decide), r1 .x14 (by decide), h14, show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_sub (by omega) (by omega), Nat.add_sub_cancel] at c14 p3
    rw [r2 .x13 (by decide), r1 .x13 (by decide), h13] at c13 m3
    refine ⟨hx1, f3, t3, ((s1.trans s2).trans s3).of_eq (by omega) (by omega), ?_, (r3 _ (by decide)).trans b10, (r3 _ (by decide)).trans b11,
      c13.trans (ofNat_add p 8), c14, (r1.trans r2 (c := halfClob) (by decide) (by decide)).trans r3 (by decide) (by decide), fun a => ?_⟩
    · rw [p3]
      by_cases h0 : k = 0
      · subst h0; rfl
      · rw [if_neg h0, if_pos (bne_iff_ne.2 (ofNat_ne (b := 0) (by omega) (by omega) h0))]
    · rw [m3, m2, m1]
      congr 1
      rw [r2 .x28 (by decide), a28, b11, bv_ofNat_sub (by unfold ent; omega) (by unfold ent; omega)]
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, bv_ofNat_toNat_of_lt (by unfold ent; omega), bv_ofNat_toNat_of_lt (by omega)]
      unfold ent; omega
  induction k with
  | zero =>
    intro sm r p s hpc hk hsm hdp hr hp hpe h7 h10 h11 h13 h14
    obtain ⟨h1, h2, t, s1, p1, -, -, c13, -, r1, m1⟩ := key 0 sm r p s hpc hk hsm hdp hr hp hpe h7 h10 h11 h13 h14
    generalize hx : digFind w 0 sm w 0 r = x at *
    have hsx : sm = x.1 := by
      simp only [cntW] at h2
      split_ifs at h2 <;> omega
    refine ⟨t, s1.of_eq (by omega) (by omega), p1, c13, r1, fun a ha => ?_, fun i hi => ?_⟩
    · rw [m1, if_neg]
      rintro rfl
      have := ha _ List.mem_cons_self
      rw [bv_ofNat_toNat_of_lt (by omega)] at this; omega
    · obtain rfl : i = 0 := by omega
      rw [Nat.mul_zero, Nat.add_zero, m1, if_pos rfl, unrankHalf, hx]; rfl
  | succ k ih =>
    intro sm r p s hpc hk hsm hdp hr hp hpe h7 h10 h11 h13 h14
    obtain ⟨h1, h2, t, s1, p1, c10, c11, c13, c14, r1, m1⟩ := key (k + 1) sm r p s hpc hk hsm hdp hr hp hpe h7 h10 h11 h13 h14
    generalize hx : digFind w (k + 1) sm w 0 r = x at *
    obtain ⟨u, s2, p2, d13, r2, m2, dg⟩ := ih (sm - x.1) x.2 (p + 8) t p1 (by omega) (by omega)
      (fun i hi y hy => by
        rw [m1, if_neg (ofNat_ne (by omega) (by omega) (by omega))]; exact hdp i hi y hy) h2 (by omega) (by omega)
      ((r1 _ (by decide)).trans h7) c10 c11 c13 c14
    refine ⟨u, (s1.trans s2).of_eq (by omega) (by omega), p2, d13.trans (by congr 1; omega), r1.trans r2 (fun _ h => h) (fun _ h => h), fun a ha => ?_, fun i hi => ?_⟩
    · have := ha _ List.mem_cons_self
      simp only at this
      rw [m2 a (fun q hq => by rw [List.mem_singleton.1 hq]; simp only; omega), m1, if_neg]
      rintro rfl
      rw [bv_ofNat_toNat_of_lt (by omega)] at this; omega
    · rw [unrankHalf, hx]
      rcases i with _ | i
      · rw [Nat.mul_zero, Nat.add_zero, m2 _ (fun q hq => by rw [List.mem_singleton.1 hq, bv_ofNat_toNat_of_lt (by omega)]; simp only; omega), m1, if_pos rfl]; rfl
      · rw [show p + 8 * (i + 1) = p + 8 + 8 * i by omega, dg i (by omega)]; rfl

/-- `unrank_half`: the digits of word number `r` among the `k`-digit words with sum `sm`. -/
theorem half_run {image : Image} {b : Word} (hc : CodeAt image b CODE_unrank_half) {tbl w V : Nat} (hw : w ≤ 54)
    (hV : V ≤ 445) (ht8 : tbl % 8 = 0) (htb : tbl ≤ 0x28000) (htl : 0x10000 ≤ tbl) (k sm r p : Nat) (s : MachineState) (hpc : s.pc = b)
    (hk : 0 < k) (hk' : k ≤ 11) (hsm : sm ≤ V) (hdp : DpInMem s tbl w V) (hr : r < cntW w k sm) (hp : p % 8 = 0) (hpe : p + 8 * k ≤ 0x10000)
    (h10 : s.getReg .x10 = BitVec.ofNat 64 r) (h11 : s.getReg .x11 = BitVec.ofNat 64 (ent tbl k sm)) (h13 : s.getReg .x13 = BitVec.ofNat 64 p)
    (h14 : s.getReg .x14 = BitVec.ofNat 64 k) :
    ∃ t, Steps image s (10 * k + 5 * sm + 2) (10 * k + 5 * sm + 2) t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x13 = BitVec.ofNat 64 (p + 8 * k) ∧ RegsPreserved (.x7 :: halfClob) s t ∧ MemEqOutside [(p, p + 8 * k)] s t ∧
      ∀ i < k, t.getMem (BitVec.ofNat 64 (p + 8 * i)) = BitVec.ofNat 64 ((unrankHalf w k sm r).getD i 0) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  obtain ⟨t1, s1, p1, a7, r1, m1⟩ := uhI_run hc s hpc
  obtain ⟨t2, s2, p2, b13, r2, m2, dg⟩ := digits_run hc hw hV ht8 htb htl k sm r p t1 p1 (by omega) hsm (fun i hi x hx => by rw [m1]; exact hdp i hi x hx) hr hp hpe a7
    ((r1 _ (by decide)).trans h10) ((r1 _ (by decide)).trans h11) ((r1 _ (by decide)).trans h13) ((r1 _ (by decide)).trans h14)
  have s3 := Steps.of_ret hc 14 rfl t2 p2
  have hr := r1.trans r2 (c := .x7 :: halfClob) (by decide) (by decide)
  refine ⟨_, ((s1.trans s2).trans s3).of_eq (by omega) (by omega), ?_, MachineState.getReg_setPC.trans b13, fun r h => MachineState.getReg_setPC.trans (hr r h),
    fun a ha => (m2 a ha).trans (m1 a), dg⟩
  change t2.getReg .x1 &&& ~~~1#64 = _
  rw [hr .x1 (by decide)]

/-! ### VerifyV (14w `CODE_unrank_halfV` from `fusion`) -/

namespace V
private def uhI : List (BitVec 32) := CODE_unrank_halfV.take 1
private def uhA : List (BitVec 32) := (CODE_unrank_halfV.drop 1).take 2
private def uhB : List (BitVec 32) := (CODE_unrank_halfV.drop 3).take 2
private def uhC : List (BitVec 32) := (CODE_unrank_halfV.drop 5).take 4
private def uhD : List (BitVec 32) := (CODE_unrank_halfV.drop 9).take 4
shrincs_block uhIs := symRun {} uhI 0x1000#64 30
shrincs_block uhAs := symRun {} uhA 0x1000#64 30
shrincs_block uhBs := symRun {} uhB 0x1000#64 30
shrincs_block uhCs := symRun {} uhC 0x1000#64 30
shrincs_block uhDs := symRun {} uhD 0x1000#64 30
private theorem uhIi : allPcIndep uhI = true := rfl
private theorem uhAi : allPcIndep uhA = true := rfl
private theorem uhBi : allPcIndep uhB = true := rfl
private theorem uhCi : allPcIndep uhC = true := rfl
private theorem uhDi : allPcIndep uhD = true := rfl

section
variable {image : Image} {b : Word} (hc : CodeAt image b CODE_unrank_halfV) (s : MachineState)
include hc

theorem uhI_run (hpc : s.pc = b) : ∃ t, Steps image s 1 1 t ∧ t.pc = b + BitVec.ofNat 64 (4 * 1) ∧ t.getReg .x7 = 8192#64 ∧
    RegsPreserved [.x7] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have h := symRun_reloc uhIs uhIi (by have h := CodeAt.sub hc 0 1 (by decide); rwa [show b + BitVec.ofNat 64 (4 * 0) = b from BitVec.add_zero b] at h) s hpc
    (by simp [Result.obligs, uhIs.res, Oblig.all])
  exact ⟨_, h, bv_reloc_eq b _ _ rfl, rfl, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩

theorem uhA_run (hpc : s.pc = b + BitVec.ofNat 64 (4 * 1)) : ∃ t, Steps image s 2 2 t ∧ t.pc = b + BitVec.ofNat 64 (4 * 3) ∧
    t.getReg .x11 = s.getReg .x11 - s.getReg .x7 ∧ t.getReg .x6 = 0#64 ∧
    RegsPreserved [.x11, .x6] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have h := symRun_reloc uhAs uhAi (CodeAt.sub hc 1 2 (by decide)) s hpc (by simp [Result.obligs, uhAs.res, Oblig.all])
  exact ⟨_, h, bv_reloc_off b _ _ _ (by simp [uhAs.res, E.eval]), rfl, rfl, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩

theorem uhB_run (hpc : s.pc = b + BitVec.ofNat 64 (4 * 3)) (hv : accessValid (s.getReg .x11) 8 = true) : ∃ t, Steps image s 2 2 t ∧
    t.pc = (if (s.getReg .x10).ult (s.getMem (s.getReg .x11)) = true then b + BitVec.ofNat 64 (4 * 9) else b + BitVec.ofNat 64 (4 * 5)) ∧
    t.getReg .x5 = s.getMem (s.getReg .x11) ∧ RegsPreserved [.x5] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have h := symRun_reloc uhBs uhBi (CodeAt.sub hc 3 2 (by decide)) s hpc
    (by simpa [Result.obligs, uhBs.res, Oblig.all, Oblig.holds, Addr.eval, E.eval] using hv)
  refine ⟨_, h, ?_, rfl, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
  exact br_pc (x := 4120#64) (y := 4104#64) rfl (by decide) (by decide)

theorem uhC_run (hpc : s.pc = b + BitVec.ofNat 64 (4 * 5)) : ∃ t, Steps image s 4 4 t ∧ t.pc = b + BitVec.ofNat 64 (4 * 3) ∧
    t.getReg .x10 = s.getReg .x10 - s.getReg .x5 ∧ t.getReg .x11 = s.getReg .x11 - 8#64 ∧ t.getReg .x6 = s.getReg .x6 + 1#64 ∧
    RegsPreserved [.x10, .x11, .x6] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have h := symRun_reloc uhCs uhCi (CodeAt.sub hc 5 4 (by decide)) s hpc (by simp [Result.obligs, uhCs.res, Oblig.all])
  refine ⟨_, h, bv_reloc_off b _ _ _ (by simp [uhCs.res, E.eval]), rfl, sub_imm _ _ 18446744073709551608#64 (by decide), rfl, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩

theorem uhD_run (hpc : s.pc = b + BitVec.ofNat 64 (4 * 9)) (hv : accessValid (s.getReg .x13) 8 = true) : ∃ t, Steps image s 4 4 t ∧
    t.pc = (if (s.getReg .x14 - 1#64 != 0#64) = true then b + BitVec.ofNat 64 (4 * 1) else b + BitVec.ofNat 64 (4 * 13)) ∧
    t.getReg .x13 = s.getReg .x13 + 8#64 ∧ t.getReg .x14 = s.getReg .x14 - 1#64 ∧
    RegsPreserved [.x13, .x14] s t ∧
    ∀ a, t.getMem a = if a = s.getReg .x13 then s.getReg .x6 else s.getMem a := by
  have h := symRun_reloc uhDs uhDi (CodeAt.sub hc 9 4 (by decide)) s hpc
    (by simpa [Result.obligs, uhDs.res, Oblig.all, Oblig.holds, Addr.eval, E.eval] using hv)
  refine ⟨_, h, ?_, rfl, ?_, SymState.regsPreserved rfl s _, fun a => ?_⟩
  · exact br_pc (x := 4064#64) (y := 4112#64) (congrArg (· != 0#64) (sub_imm (s.getReg .x14) 1#64 18446744073709551615#64 (by decide))) (by decide) (by decide)
  · exact sub_imm _ _ 18446744073709551615#64 (by decide)
  · simp only [SymState.toState_getMem, uhDs.res, memEval, Addr.eval, E.eval, BinOp.eval, BitVec.add_zero]
end

/-- The scan for one digit. -/
theorem scan_run {image : Image} {b : Word} (hc : CodeAt image b CODE_unrank_halfV) {tbl w V k sm : Nat} (hw : w ≤ 54) (hk : k ≤ 10) (hsm : sm ≤ V)
    (hV : V ≤ 444) (ht8 : tbl % 8 = 0) (htb : tbl ≤ 0x28000) : ∀ (fuel d r : Nat) (s : MachineState), s.pc = b + BitVec.ofNat 64 (4 * 3) →
    DpInMem s tbl w V → r < ∑ j ∈ Finset.range fuel, dc w k sm (d + j) → r < 2 ^ 64 →
    s.getReg .x10 = BitVec.ofNat 64 r → s.getReg .x11 = BitVec.ofNat 64 (ent tbl k (sm - d)) →
    s.getReg .x6 = BitVec.ofNat 64 d →
    ∃ t, Steps image s (6 * ((find (dc w k sm) fuel d r).1 - d) + 2) (6 * ((find (dc w k sm) fuel d r).1 - d) + 2) t ∧
      t.pc = b + BitVec.ofNat 64 (4 * 9) ∧ t.getReg .x10 = BitVec.ofNat 64 (find (dc w k sm) fuel d r).2 ∧
      t.getReg .x11 = BitVec.ofNat 64 (ent tbl k (sm - (find (dc w k sm) fuel d r).1)) ∧
      t.getReg .x6 = BitVec.ofNat 64 (find (dc w k sm) fuel d r).1 ∧
      RegsPreserved [.x5, .x10, .x11, .x6] s t ∧ ∀ a, t.getMem a = s.getMem a
  | 0, _, _, _, _, _, hr, _, _, _, _ => by simp at hr
  | fuel + 1, d, r, s, hpc, hdp, hr, hr64, h10, h11, h6 => by
    have hd := dc_le hr
    have he : 8 ≤ ent tbl k (sm - d) ∧ ent tbl k (sm - d) < 2 ^ 24 - 8 ∧ ent tbl k (sm - d) % 8 = 0 := by unfold ent; omega
    obtain ⟨t1, s1, p1, v1, r1, m1⟩ := uhB_run hc s hpc (by
      rw [h11]; exact accessValid_of_nat _ 8 (by rw [bv_ofNat_toNat_of_lt (by omega)]; unfold MEMORY_BYTES; omega) (by rw [bv_ofNat_toNat_of_lt (by omega)]; omega))
    have hmem : s.getMem (s.getReg .x11) = BitVec.ofNat 64 (dc w k sm d) := by
      rw [h11, dc, if_pos hd]; exact hdp k (by omega) (sm - d) (by omega)
    have hlt : dc w k sm d < 2 ^ 64 := by rw [dc, if_pos hd]; exact cnt_lt64 hw (by omega) _
    rw [hmem, h10, BitVec.ult, bv_ofNat_toNat_of_lt hr64, bv_ofNat_toNat_of_lt hlt] at p1
    simp only [decide_eq_true_eq] at p1
    rw [find]
    by_cases hlt' : r < dc w k sm d
    · rw [if_pos hlt'] at p1 ⊢
      exact ⟨t1, s1.of_eq (by simp) (by simp), p1, (r1 _ (by decide)).trans h10, (r1 _ (by decide)).trans h11, (r1 _ (by decide)).trans h6, r1.mono (by decide), m1⟩
    · rw [if_neg hlt'] at p1 ⊢
      have hr' := sum_shift hr hlt'
      have hd' := dc_le hr'
      obtain ⟨t2, s2, p2, v10, v11, v6, r2, m2⟩ := uhC_run hc t1 p1
      have hf := find_spec (dc w k sm) fuel (d + 1) _ hr'
      obtain ⟨t3, s3, p3, w10, w11, w6, r3, m3⟩ := scan_run hc hw hk hsm hV ht8 htb fuel (d + 1) (r - dc w k sm d) t2 p2
        (fun i hi x hx => by rw [m2, m1]; exact hdp i hi x hx) hr' (by omega)
        (by rw [v10, r1 .x10 (by decide), h10, v1, hmem, bv_ofNat_sub (by omega) hr64])
        (by rw [v11, r1 .x11 (by decide), h11, show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_sub (by omega) (by omega)]
            congr 1; unfold ent; omega)
        (by rw [v6, r1 .x6 (by decide), h6, show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, ofNat_add])
      refine ⟨t3, ((s1.trans s2).trans s3).of_eq (by omega) (by omega), p3, w10, w11, w6, ?_, fun a => by rw [m3, m2, m1]⟩
      exact ((r1.trans r2 (c := [.x5, .x10, .x11, .x6]) (by decide) (by decide)).trans r3 (by decide) (by decide))

def halfClob : List Reg := [.x5, .x6, .x10, .x11, .x13, .x14, .x28]

/-- The digit loop. -/
theorem digits_run {image : Image} {b : Word} (hc : CodeAt image b CODE_unrank_halfV) {tbl w V : Nat} (hw : w ≤ 54)
    (hV : V ≤ 444) (ht8 : tbl % 8 = 0) (htb : tbl ≤ 0x28000) (htl : 0x10000 ≤ tbl) : ∀ (k sm r p : Nat) (s : MachineState), s.pc = b + BitVec.ofNat 64 (4 * 1) →
    k ≤ 10 → sm ≤ V → DpInMem s tbl w V → r < cntW w (k + 1) sm → p % 8 = 0 → p + 8 * (k + 1) ≤ 0x10000 → s.getReg .x7 = 8192#64 →
    s.getReg .x10 = BitVec.ofNat 64 r → s.getReg .x11 = BitVec.ofNat 64 (ent tbl (k + 1) sm) → s.getReg .x13 = BitVec.ofNat 64 p →
    s.getReg .x14 = BitVec.ofNat 64 (k + 1) →
    ∃ t, Steps image s (8 * (k + 1) + 6 * sm) (8 * (k + 1) + 6 * sm) t ∧ t.pc = b + BitVec.ofNat 64 (4 * 13) ∧
      t.getReg .x13 = BitVec.ofNat 64 (p + 8 * (k + 1)) ∧ RegsPreserved halfClob s t ∧ MemEqOutside [(p, p + 8 * (k + 1))] s t ∧
      ∀ i < k + 1, t.getMem (BitVec.ofNat 64 (p + 8 * i)) = BitVec.ofNat 64 ((unrankHalf w (k + 1) sm r).getD i 0) := by
  intro k
  -- one digit
  have key : ∀ (k sm r p : Nat) (s : MachineState), s.pc = b + BitVec.ofNat 64 (4 * 1) →
      k ≤ 10 → sm ≤ V → DpInMem s tbl w V → r < cntW w (k + 1) sm → p % 8 = 0 → p + 8 * (k + 1) ≤ 0x10000 → s.getReg .x7 = 8192#64 →
      s.getReg .x10 = BitVec.ofNat 64 r → s.getReg .x11 = BitVec.ofNat 64 (ent tbl (k + 1) sm) → s.getReg .x13 = BitVec.ofNat 64 p →
      s.getReg .x14 = BitVec.ofNat 64 (k + 1) →
      let x := digFind w k sm w 0 r
      x.1 ≤ sm ∧ x.2 < cntW w k (sm - x.1) ∧ ∃ t, Steps image s (8 + 6 * x.1) (8 + 6 * x.1) t ∧
        t.pc = (if k = 0 then b + BitVec.ofNat 64 (4 * 13) else b + BitVec.ofNat 64 (4 * 1)) ∧ t.getReg .x10 = BitVec.ofNat 64 x.2 ∧
        t.getReg .x11 = BitVec.ofNat 64 (ent tbl k (sm - x.1)) ∧ t.getReg .x13 = BitVec.ofNat 64 (p + 8) ∧ t.getReg .x14 = BitVec.ofNat 64 k ∧
        RegsPreserved halfClob s t ∧ ∀ a, t.getMem a = if a = BitVec.ofNat 64 p then BitVec.ofNat 64 x.1 else s.getMem a := by
    intro k sm r p s hpc hk hsm hdp hr hp hpe h7 h10 h11 h13 h14 x
    have hxe : x = find (dc w k sm) w 0 r := digFind_eq ..
    have hr' : r < ∑ j ∈ Finset.range w, dc w k sm (0 + j) := by simp only [Nat.zero_add]; exact hr
    obtain ⟨-, -, f3, -⟩ := find_spec _ _ _ _ hr'
    rw [← hxe] at f3
    have hx1 : x.1 ≤ sm := by by_contra h; rw [dc, if_neg h] at f3; omega
    rw [dc, if_pos hx1] at f3
    obtain ⟨t1, s1, p1, a11, a6, r1, m1⟩ := uhA_run hc s hpc
    have e1 : s.getReg .x11 - s.getReg .x7 = BitVec.ofNat 64 (ent tbl k sm) := by
      rw [h11, h7, show (8192#64 : Word) = BitVec.ofNat 64 8192 from rfl, bv_ofNat_sub (by unfold ent; omega) (by unfold ent; omega)]
      exact congrArg (BitVec.ofNat 64) (by unfold ent; omega)
    rw [e1] at a11
    obtain ⟨t2, s2, p2, b10, b11, b6, r2, m2⟩ := scan_run hc hw hk hsm hV ht8 htb w 0 r t1 p1 (fun i hi x hx => by rw [m1]; exact hdp i hi x hx) hr'
      (hr.trans (cnt_lt64 hw (by omega) _)) ((r1 _ (by decide)).trans h10) a11 a6
    rw [← hxe] at s2 b10 b11 b6
    obtain ⟨t3, s3, p3, c13, c14, r3, m3⟩ := uhD_run hc t2 p2 (by
      rw [r2 .x13 (by decide), r1 .x13 (by decide), h13]; exact valid8 hp (by unfold MEMORY_BYTES; omega))
    rw [r2 .x14 (by decide), r1 .x14 (by decide), h14, show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, bv_ofNat_sub (by omega) (by omega), Nat.add_sub_cancel] at c14 p3
    rw [r2 .x13 (by decide), r1 .x13 (by decide), h13] at c13 m3
    refine ⟨hx1, f3, t3, ((s1.trans s2).trans s3).of_eq (by omega) (by omega), ?_, (r3 _ (by decide)).trans b10, (r3 _ (by decide)).trans b11,
      c13.trans (ofNat_add p 8), c14, (r1.trans r2 (c := halfClob) (by decide) (by decide)).trans r3 (by decide) (by decide), fun a => ?_⟩
    · rw [p3]
      by_cases h0 : k = 0
      · subst h0; rfl
      · rw [if_neg h0, if_pos (bne_iff_ne.2 (ofNat_ne (b := 0) (by omega) (by omega) h0))]
    · rw [m3, m2, m1, b6]
  induction k with
  | zero =>
    intro sm r p s hpc hk hsm hdp hr hp hpe h7 h10 h11 h13 h14
    obtain ⟨h1, h2, t, s1, p1, -, -, c13, -, r1, m1⟩ := key 0 sm r p s hpc hk hsm hdp hr hp hpe h7 h10 h11 h13 h14
    generalize hx : digFind w 0 sm w 0 r = x at *
    have hsx : sm = x.1 := by
      simp only [cntW] at h2
      split_ifs at h2 <;> omega
    refine ⟨t, s1.of_eq (by omega) (by omega), p1, c13, r1, fun a ha => ?_, fun i hi => ?_⟩
    · rw [m1, if_neg]
      rintro rfl
      have := ha _ List.mem_cons_self
      rw [bv_ofNat_toNat_of_lt (by omega)] at this; omega
    · obtain rfl : i = 0 := by omega
      rw [Nat.mul_zero, Nat.add_zero, m1, if_pos rfl, unrankHalf, hx]; rfl
  | succ k ih =>
    intro sm r p s hpc hk hsm hdp hr hp hpe h7 h10 h11 h13 h14
    obtain ⟨h1, h2, t, s1, p1, c10, c11, c13, c14, r1, m1⟩ := key (k + 1) sm r p s hpc hk hsm hdp hr hp hpe h7 h10 h11 h13 h14
    generalize hx : digFind w (k + 1) sm w 0 r = x at *
    obtain ⟨u, s2, p2, d13, r2, m2, dg⟩ := ih (sm - x.1) x.2 (p + 8) t p1 (by omega) (by omega)
      (fun i hi y hy => by
        rw [m1, if_neg (ofNat_ne (by omega) (by omega) (by omega))]; exact hdp i hi y hy) h2 (by omega) (by omega)
      ((r1 _ (by decide)).trans h7) c10 c11 c13 c14
    refine ⟨u, (s1.trans s2).of_eq (by omega) (by omega), p2, d13.trans (by congr 1; omega), r1.trans r2 (fun _ h => h) (fun _ h => h), fun a ha => ?_, fun i hi => ?_⟩
    · have := ha _ List.mem_cons_self
      simp only at this
      rw [m2 a (fun q hq => by rw [List.mem_singleton.1 hq]; simp only; omega), m1, if_neg]
      rintro rfl
      rw [bv_ofNat_toNat_of_lt (by omega)] at this; omega
    · rw [unrankHalf, hx]
      rcases i with _ | i
      · rw [Nat.mul_zero, Nat.add_zero, m2 _ (fun q hq => by rw [List.mem_singleton.1 hq, bv_ofNat_toNat_of_lt (by omega)]; simp only; omega), m1, if_pos rfl]; rfl
      · rw [show p + 8 * (i + 1) = p + 8 + 8 * i by omega, dg i (by omega)]; rfl

/-- `unrank_half`: the digits of word number `r` among the `k`-digit words with sum `sm`. -/
theorem half_run {image : Image} {b : Word} (hc : CodeAt image b CODE_unrank_halfV) {tbl w V : Nat} (hw : w ≤ 54)
    (hV : V ≤ 444) (ht8 : tbl % 8 = 0) (htb : tbl ≤ 0x28000) (htl : 0x10000 ≤ tbl) (k sm r p : Nat) (s : MachineState) (hpc : s.pc = b)
    (hk : 0 < k) (hk' : k ≤ 11) (hsm : sm ≤ V) (hdp : DpInMem s tbl w V) (hr : r < cntW w k sm) (hp : p % 8 = 0) (hpe : p + 8 * k ≤ 0x10000)
    (h10 : s.getReg .x10 = BitVec.ofNat 64 r) (h11 : s.getReg .x11 = BitVec.ofNat 64 (ent tbl k sm)) (h13 : s.getReg .x13 = BitVec.ofNat 64 p)
    (h14 : s.getReg .x14 = BitVec.ofNat 64 k) :
    ∃ t, Steps image s (8 * k + 6 * sm + 2) (8 * k + 6 * sm + 2) t ∧ t.pc = s.getReg .x1 &&& ~~~1#64 ∧
      t.getReg .x13 = BitVec.ofNat 64 (p + 8 * k) ∧ RegsPreserved (.x7 :: halfClob) s t ∧ MemEqOutside [(p, p + 8 * k)] s t ∧
      ∀ i < k, t.getMem (BitVec.ofNat 64 (p + 8 * i)) = BitVec.ofNat 64 ((unrankHalf w k sm r).getD i 0) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  obtain ⟨t1, s1, p1, a7, r1, m1⟩ := uhI_run hc s hpc
  obtain ⟨t2, s2, p2, b13, r2, m2, dg⟩ := digits_run hc hw hV ht8 htb htl k sm r p t1 p1 (by omega) hsm (fun i hi x hx => by rw [m1]; exact hdp i hi x hx) hr hp hpe a7
    ((r1 _ (by decide)).trans h10) ((r1 _ (by decide)).trans h11) ((r1 _ (by decide)).trans h13) ((r1 _ (by decide)).trans h14)
  have s3 := Steps.of_ret hc 13 rfl t2 p2
  have hr := r1.trans r2 (c := .x7 :: halfClob) (by decide) (by decide)
  refine ⟨_, ((s1.trans s2).trans s3).of_eq (by omega) (by omega), ?_, MachineState.getReg_setPC.trans b13, fun r h => MachineState.getReg_setPC.trans (hr r h),
    fun a ha => (m2 a ha).trans (m1 a), dg⟩
  change t2.getReg .x1 &&& ~~~1#64 = _
  rw [hr .x1 (by decide)]

end V

abbrev half_runV := @V.half_run

end ShrincsGolfCandidate.S2769.Machine.WDp
