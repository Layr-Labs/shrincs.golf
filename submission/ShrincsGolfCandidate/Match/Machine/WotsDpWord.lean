import ShrincsGolfCandidate.Match.Machine.WotsDpHalf

/-! # Lane W: the blocks of `unrank_wots` and the search for the split -/

namespace ShrincsGolfCandidate.S2769.Machine.WDp

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.S2795 ShrincsGolfCandidate.S2795.WotsCode ShrincsGolfCandidate.S2795.Machine.VfCommonHelpers
open ShrincsGolfCandidate.M167_2832.Machine.Rv ShrincsGolfCandidate.S2795.Machine.Img
open ShrincsGolfCandidate.S2795.Machine.Base ShrincsGolfCandidate.S2795.Machine.MemPreds ShrincsGolfCandidate.S2795.Machine.Specs

set_option maxRecDepth 8000

private def uwP : List (BitVec 32) := CODE_unrank_wots.take 6
private def uwQ : List (BitVec 32) := (CODE_unrank_wots.drop 6).take 12
private def uwA : List (BitVec 32) := (CODE_unrank_wots.drop 18).take 5
private def uwB : List (BitVec 32) := (CODE_unrank_wots.drop 23).take 1
private def uwC : List (BitVec 32) := (CODE_unrank_wots.drop 24).take 1
private def uwD : List (BitVec 32) := (CODE_unrank_wots.drop 25).take 7
private def uwF : List (BitVec 32) := (CODE_unrank_wots.drop 32).take 3
private def uwG : List (BitVec 32) := (CODE_unrank_wots.drop 36).take 5
private def uwH : List (BitVec 32) := (CODE_unrank_wots.drop 42).take 3
private def uwR : List (BitVec 32) := (CODE_unrank_wots.drop 46).take 6
shrincs_block uwPs := symRun {} uwP 0x1000#64 30
shrincs_block uwQs := symRun {} uwQ 0x1000#64 30
shrincs_block uwAs := symRun {} uwA 0x1000#64 30
shrincs_block uwBs := symRun {} uwB 0x1000#64 30
shrincs_block uwCs := symRun {} uwC 0x1000#64 30
shrincs_block uwDs := symRun {} uwD 0x1000#64 30
shrincs_block uwFs := symRun {} uwF 0x1000#64 30
shrincs_block uwGs := symRun {} uwG 0x1000#64 30
shrincs_block uwHs := symRun {} uwH 0x1000#64 30
shrincs_block uwRs := symRun {} uwR 0x1000#64 30
private theorem uwPi : allPcIndep uwP = true := rfl
private theorem uwQi : allPcIndep uwQ = true := rfl
private theorem uwAi : allPcIndep uwA = true := rfl
private theorem uwBi : allPcIndep uwB = true := rfl
private theorem uwCi : allPcIndep uwC = true := rfl
private theorem uwDi : allPcIndep uwD = true := rfl
private theorem uwFi : allPcIndep uwF = true := rfl
private theorem uwGi : allPcIndep uwG = true := rfl
private theorem uwHi : allPcIndep uwH = true := rfl
private theorem uwRi : allPcIndep uwR = true := rfl

theorem call_run {image : Image} {b : Word} {code : List (BitVec 32)} (hc : CodeAt image b code) (idx : Nat) {w : BitVec 32} {off : BitVec 21}
    (hw : code[idx]? = some w) (hd : decodeInstruction w = some (.base (.JAL .x1 off))) (s : MachineState) (hpc : s.pc = b + BitVec.ofNat 64 (4 * idx)) :
    ∃ t, Steps image s 1 1 t ∧ t.pc = b + BitVec.ofNat 64 (4 * idx) + signExtend21 off ∧ t.getReg .x1 = b + BitVec.ofNat 64 (4 * (idx + 1)) ∧
      RegsPreserved [.x1] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have hs := Steps.of_jal_ra ((CodeAt.fetch_at hc idx w hw s hpc).trans hd)
  refine ⟨_, hs, by rw [← hpc]; rfl, ?_, fun r hr => jal_getReg_ne _ _ _ (fun h => hr (by simp [h])), jal_getMem _ _ _⟩
  rw [jal_getReg_x1, hpc, BitVec.add_assoc, Nat.mul_succ]
  exact congrArg (b + ·) (ofNat_add _ 4)

section
variable {image : Image} {b : Word} (hc : CodeAt image b CODE_unrank_wots) (s : MachineState)
include hc

theorem uwP_run (hpc : s.pc = b) (hsp : StackOK s 48) : ∃ t S, (s.getReg .x2).toNat = S + 48 ∧ Steps image s 6 6 t ∧ t.pc = b + BitVec.ofNat 64 (4 * 6) ∧
    t.getReg .x2 = BitVec.ofNat 64 S ∧ RegsPreserved [.x2] s t ∧ MemEqOutside [(S, S + 48)] s t ∧
    t.getMem (BitVec.ofNat 64 S) = s.getReg .x1 ∧ t.getMem (BitVec.ofNat 64 (S + 8)) = s.getReg .x8 ∧ t.getMem (BitVec.ofNat 64 (S + 16)) = s.getReg .x9 ∧
    t.getMem (BitVec.ofNat 64 (S + 24)) = s.getReg .x18 ∧ t.getMem (BitVec.ofNat 64 (S + 32)) = s.getReg .x19 := by
  obtain ⟨h1, h2, h3⟩ := hsp
  obtain ⟨S, hS⟩ : ∃ S, (s.getReg .x2).toNat = S + 48 := ⟨(s.getReg .x2).toNat - 48, by omega⟩
  have hM : S + 48 ≤ 2 ^ 24 := by unfold MEMORY_BYTES at h3; omega
  have e : ∀ j ≤ 48, s.getReg .x2 + BitVec.ofNat 64 (2 ^ 64 - j) = BitVec.ofNat 64 (S + 48 - j) := fun j hj => by rw [bv_add_neg_imm (by omega), hS]
  have e0 : s.getReg .x2 + 18446744073709551568#64 = BitVec.ofNat 64 S := e 48 (by omega)
  have e1 : s.getReg .x2 + 18446744073709551576#64 = BitVec.ofNat 64 (S + 8) := e 40 (by omega)
  have e2 : s.getReg .x2 + 18446744073709551584#64 = BitVec.ofNat 64 (S + 16) := e 32 (by omega)
  have e3 : s.getReg .x2 + 18446744073709551592#64 = BitVec.ofNat 64 (S + 24) := e 24 (by omega)
  have e4 : s.getReg .x2 + 18446744073709551600#64 = BitVec.ofNat 64 (S + 32) := e 16 (by omega)
  have h := symRun_reloc uwPs uwPi (by have h := CodeAt.sub hc 0 6 (by decide); rwa [show b + BitVec.ofNat 64 (4 * 0) = b from BitVec.add_zero b] at h) s hpc (by
    simp only [Result.obligs, uwPs.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, e0, e1, e2, e3, e4]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> exact valid8 (by omega) (by unfold MEMORY_BYTES; omega))
  have hm : ∀ a, (uwPs.res.st.toState s (uwPs.res.pc.eval s + (b - 0x1000#64))).getMem a = if a = BitVec.ofNat 64 (S + 32) then s.getReg .x19 else
      if a = BitVec.ofNat 64 (S + 24) then s.getReg .x18 else if a = BitVec.ofNat 64 (S + 16) then s.getReg .x9 else
      if a = BitVec.ofNat 64 (S + 8) then s.getReg .x8 else if a = BitVec.ofNat 64 S then s.getReg .x1 else s.getMem a := fun a => by
    simp only [SymState.toState_getMem, uwPs.res, memEval, Addr.eval, E.eval, e0, e1, e2, e3, e4]
  refine ⟨_, S, hS, h, bv_reloc_eq b _ _ rfl, e0, SymState.regsPreserved rfl s _, fun a ha => ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := ha _ List.mem_cons_self
    simp only at this
    have n : ∀ j < 48, a ≠ BitVec.ofNat 64 (S + j) := fun j hj hq => by rw [hq, bv_ofNat_toNat_of_lt (by omega)] at this; omega
    rw [hm, if_neg (n 32 (by omega)), if_neg (n 24 (by omega)), if_neg (n 16 (by omega)), if_neg (n 8 (by omega)), if_neg (show a ≠ BitVec.ofNat 64 S from n 0 (by omega))]
  all_goals
    have n : ∀ i < 48, ∀ j < 48, i ≠ j → BitVec.ofNat 64 (S + i) ≠ BitVec.ofNat 64 (S + j) := fun i hi j hj hq => ofNat_ne (by omega) (by omega) (by omega)
    rw [hm]
  · have n0 : ∀ j < 48, 0 ≠ j → BitVec.ofNat 64 S ≠ BitVec.ofNat 64 (S + j) := n 0 (by omega)
    rw [if_neg (n0 32 (by omega) (by omega)), if_neg (n0 24 (by omega) (by omega)), if_neg (n0 16 (by omega) (by omega)), if_neg (n0 8 (by omega) (by omega)), if_pos rfl]
  · rw [if_neg (n 8 (by omega) 32 (by omega) (by omega)), if_neg (n 8 (by omega) 24 (by omega) (by omega)), if_neg (n 8 (by omega) 16 (by omega) (by omega)), if_pos rfl]
  · rw [if_neg (n 16 (by omega) 32 (by omega) (by omega)), if_neg (n 16 (by omega) 24 (by omega) (by omega)), if_pos rfl]
  · rw [if_neg (n 24 (by omega) 32 (by omega) (by omega)), if_pos rfl]
  · rw [if_pos rfl]

theorem uwQ_run (hpc : s.pc = b + BitVec.ofNat 64 (4 * 6)) {l : Nat} (hl : l < 4) {m : Word} (hm : MetaAt s m l) (hm8 : m.toNat % 8 = 0)
    (hmhi : m.toNat + 128 ≤ MEMORY_BYTES) (h10 : s.getReg .x10 = m) : ∃ t, Steps image s 12 12 t ∧ t.pc = b + BitVec.ofNat 64 (4 * 18) ∧
    t.getReg .x8 = BitVec.ofNat 64 (ent (dpA l) 11 0) ∧ t.getReg .x9 = BitVec.ofNat 64 (ent (dpA l) (htRight l) (htV l)) ∧
    t.getReg .x18 = BitVec.ofNat 64 (htRight l) ∧ RegsPreserved [.x5, .x6, .x8, .x9, .x18] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have g1 : s.getMem (m + 96#64) = BitVec.ofNat 64 (dpA l) := hm.get (i := 12) hl (by decide)
  have g2 : s.getMem (m + 24#64) = BitVec.ofNat 64 (htL l) := hm.get (i := 3) hl (by decide)
  have g3 : s.getMem (m + 40#64) = BitVec.ofNat 64 (htV l) := hm.get (i := 5) hl (by decide)
  have v : ∀ j, j % 8 = 0 → j < 128 → accessValid (m + BitVec.ofNat 64 j) 8 = true := fun j hj hj' => by
    unfold MEMORY_BYTES at hmhi
    have : (m + BitVec.ofNat 64 j).toNat = m.toNat + j := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    exact accessValid_of_nat _ 8 (by rw [this]; unfold MEMORY_BYTES; omega) (by rw [this]; omega)
  have h := symRun_reloc uwQs uwQi (CodeAt.sub hc 6 12 (by decide)) s hpc (by
    simp only [Result.obligs, uwQs.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h10]
    exact ⟨v 40 (by decide) (by decide), v 24 (by decide) (by decide), v 96 (by decide) (by decide)⟩)
  refine ⟨_, h, bv_reloc_off b _ _ _ (by simp [uwQs.res, E.eval]), ?_, ?_, ?_, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩ <;>
    simp only [SymState.toState_getReg, uwQs.res, RegFile.get, E.eval, BinOp.eval, h10, g1, g2, g3] <;> clear h g1 g2 g3 hm <;>
    interval_cases l <;> decide

/-- One comparison of the word number `r` with the block size `x * y`. -/
theorem cmp_run (hpc : s.pc = b + BitVec.ofNat 64 (4 * 18)) {r x y : Nat} (hr : r < 2 ^ 128) (hx : x < 2 ^ 64) (hy : y < 2 ^ 64)
    (v8 : accessValid (s.getReg .x8) 8 = true) (v9 : accessValid (s.getReg .x9) 8 = true)
    (h8 : s.getMem (s.getReg .x8) = BitVec.ofNat 64 x) (h9 : s.getMem (s.getReg .x9) = BitVec.ofNat 64 y)
    (h11 : s.getReg .x11 = BitVec.ofNat 64 r) (h12 : s.getReg .x12 = BitVec.ofNat 64 (r / 2 ^ 64)) :
    ∃ t k c, k ≤ 7 ∧ c ≤ 13 ∧ Steps image s k c t ∧ t.pc = (if r < x * y then b + BitVec.ofNat 64 (4 * 32) else b + BitVec.ofNat 64 (4 * 25)) ∧
      t.getReg .x7 = BitVec.ofNat 64 (x * y) ∧ t.getReg .x28 = BitVec.ofNat 64 (x * y / 2 ^ 64) ∧ t.getReg .x15 = BitVec.ofNat 64 y ∧
      RegsPreserved [.x5, .x7, .x15, .x28] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have hP : x * y < 2 ^ 128 := by
    rw [show (2 : Nat) ^ 128 = 2 ^ 64 * 2 ^ 64 from rfl]; exact Nat.mul_lt_mul_of_lt_of_lt hx hy
  have e7 : BitVec.ofNat 64 x * BitVec.ofNat 64 y = BitVec.ofNat 64 (x * y) := bv_ofNat_mul x y
  have e28 : rv64_mulhu (BitVec.ofNat 64 x) (BitVec.ofNat 64 y) = BitVec.ofNat 64 (x * y / 2 ^ 64) := by
    apply BitVec.eq_of_toNat_eq
    rw [rv64_mulhu_toNat, bv_ofNat_toNat_of_lt hx, bv_ofNat_toNat_of_lt hy, bv_ofNat_toNat_of_lt (by omega)]
  have h := symRun_reloc uwAs uwAi (CodeAt.sub hc 18 5 (by decide)) s hpc
    (by simpa [Result.obligs, uwAs.res, Oblig.all, Oblig.holds, Addr.eval, E.eval] using ⟨v9, v8⟩)
  have p : (uwAs.res.st.toState s (uwAs.res.pc.eval s + (b + BitVec.ofNat 64 (4 * 18) - 0x1000#64))).pc =
      if ((s.getReg .x12).ult (rv64_mulhu (s.getMem (s.getReg .x8)) (s.getMem (s.getReg .x9)))) = true then b + BitVec.ofNat 64 (4 * 32) else b + BitVec.ofNat 64 (4 * 23) :=
    br_pc (x := 4152#64) (y := 4116#64) rfl (by decide) (by decide)
  have g7 : (uwAs.res.st.toState s (uwAs.res.pc.eval s + (b + BitVec.ofNat 64 (4 * 18) - 0x1000#64))).getReg .x7 = s.getMem (s.getReg .x8) * s.getMem (s.getReg .x9) := rfl
  have g28 : (uwAs.res.st.toState s (uwAs.res.pc.eval s + (b + BitVec.ofNat 64 (4 * 18) - 0x1000#64))).getReg .x28 =
    rv64_mulhu (s.getMem (s.getReg .x8)) (s.getMem (s.getReg .x9)) := rfl
  have g15 : (uwAs.res.st.toState s (uwAs.res.pc.eval s + (b + BitVec.ofNat 64 (4 * 18) - 0x1000#64))).getReg .x15 = s.getMem (s.getReg .x9) := rfl
  have rp : RegsPreserved [.x5, .x7, .x15, .x28] s _ := SymState.regsPreserved (st := uwAs.res.st) rfl s (uwAs.res.pc.eval s + (b + BitVec.ofNat 64 (4 * 18) - 0x1000#64))
  have mp := SymState.memEq_of_nil (st := uwAs.res.st) rfl s (uwAs.res.pc.eval s + (b + BitVec.ofNat 64 (4 * 18) - 0x1000#64))
  have hst : uwAs.res.steps = 5 ∧ uwAs.res.cycles = 11 := ⟨rfl, rfl⟩
  rw [hst.1, hst.2] at h
  generalize uwAs.res.st.toState s (uwAs.res.pc.eval s + (b + BitVec.ofNat 64 (4 * 18) - 0x1000#64)) = t at *
  rw [h8, h9, e7] at g7
  rw [h8, h9, e28] at g28
  rw [h9] at g15
  rw [h8, h9, e28, h12, ofNat_ult (by omega) (by omega)] at p
  simp only [decide_eq_true_eq] at p
  by_cases c1 : r / 2 ^ 64 < x * y / 2 ^ 64
  · rw [if_pos c1] at p
    exact ⟨t, 5, 11, by omega, by omega, h, by rw [p, if_pos (by omega)], g7, g28, g15, rp, mp⟩
  rw [if_neg c1] at p
  have h' := symRun_reloc uwBs uwBi (CodeAt.sub hc 23 1 (by decide)) t p (by simp [Result.obligs, uwBs.res, Oblig.all])
  have p' : (uwBs.res.st.toState t (uwBs.res.pc.eval t + (b + BitVec.ofNat 64 (4 * 23) - 0x1000#64))).pc =
      if (t.getReg .x12 != t.getReg .x28) = true then b + BitVec.ofNat 64 (4 * 25) else b + BitVec.ofNat 64 (4 * 24) :=
    br_pc (x := 4104#64) (y := 4100#64) rfl (by decide) (by decide)
  have rp' : RegsPreserved [] t _ := SymState.regsPreserved (st := uwBs.res.st) rfl t (uwBs.res.pc.eval t + (b + BitVec.ofNat 64 (4 * 23) - 0x1000#64))
  have mp' := SymState.memEq_of_nil (st := uwBs.res.st) rfl t (uwBs.res.pc.eval t + (b + BitVec.ofNat 64 (4 * 23) - 0x1000#64))
  have hst : uwBs.res.steps = 1 ∧ uwBs.res.cycles = 1 := ⟨rfl, rfl⟩
  rw [hst.1, hst.2] at h'
  generalize uwBs.res.st.toState t (uwBs.res.pc.eval t + (b + BitVec.ofNat 64 (4 * 23) - 0x1000#64)) = u at *
  have R : ∀ q, u.getReg q = t.getReg q := fun q => rp' q (by simp)
  rw [g28, rp .x12 (by decide), h12] at p'
  by_cases c2 : r / 2 ^ 64 = x * y / 2 ^ 64
  · rw [c2, if_neg (by simp)] at p'
    have h2 := symRun_reloc uwCs uwCi (CodeAt.sub hc 24 1 (by decide)) u p' (by simp [Result.obligs, uwCs.res, Oblig.all])
    have p2 : (uwCs.res.st.toState u (uwCs.res.pc.eval u + (b + BitVec.ofNat 64 (4 * 24) - 0x1000#64))).pc =
        if (u.getReg .x11).ult (u.getReg .x7) = true then b + BitVec.ofNat 64 (4 * 32) else b + BitVec.ofNat 64 (4 * 25) :=
      br_pc (x := 4128#64) (y := 4100#64) rfl (by decide) (by decide)
    have rp2 : RegsPreserved [] u _ := SymState.regsPreserved (st := uwCs.res.st) rfl u (uwCs.res.pc.eval u + (b + BitVec.ofNat 64 (4 * 24) - 0x1000#64))
    have mp2 := SymState.memEq_of_nil (st := uwCs.res.st) rfl u (uwCs.res.pc.eval u + (b + BitVec.ofNat 64 (4 * 24) - 0x1000#64))
    have hst : uwCs.res.steps = 1 ∧ uwCs.res.cycles = 1 := ⟨rfl, rfl⟩
    rw [hst.1, hst.2] at h2
    generalize uwCs.res.st.toState u (uwCs.res.pc.eval u + (b + BitVec.ofNat 64 (4 * 24) - 0x1000#64)) = v at *
    have R2 : ∀ q, v.getReg q = t.getReg q := fun q => (rp2 q (by simp)).trans (R q)
    rw [R, R, g7, rp .x11 (by decide), h11, BitVec.ult, BitVec.toNat_ofNat, BitVec.toNat_ofNat] at p2
    simp only [decide_eq_true_eq] at p2
    refine ⟨v, _, _, by omega, by omega, (h.trans h').trans h2, ?_, (R2 _).trans g7, (R2 _).trans g28, (R2 _).trans g15,
      fun q hq => (R2 q).trans (rp q hq), fun a => (mp2 a).trans ((mp' a).trans (mp a))⟩
    rw [p2]
    by_cases c3 : r % 2 ^ 64 < x * y % 2 ^ 64
    · rw [if_pos c3, if_pos (by omega)]
    · rw [if_neg c3, if_neg (by omega)]
  · rw [if_pos (bne_iff_ne.2 (ofNat_ne (by omega) (by omega) c2))] at p'
    exact ⟨u, _, _, by omega, by omega, h.trans h', by rw [p', if_neg (by omega)], (R _).trans g7, (R _).trans g28, (R _).trans g15,
      fun q hq => (R q).trans (rp q hq), fun a => (mp' a).trans (mp a)⟩

theorem uwD_run (hpc : s.pc = b + BitVec.ofNat 64 (4 * 25)) {r P : Nat} (hP : P ≤ r) (hr : r < 2 ^ 128)
    (h11 : s.getReg .x11 = BitVec.ofNat 64 r) (h12 : s.getReg .x12 = BitVec.ofNat 64 (r / 2 ^ 64))
    (h7 : s.getReg .x7 = BitVec.ofNat 64 P) (h28 : s.getReg .x28 = BitVec.ofNat 64 (P / 2 ^ 64)) :
    ∃ t, Steps image s 7 7 t ∧ t.pc = b + BitVec.ofNat 64 (4 * 18) ∧ t.getReg .x8 = s.getReg .x8 + 8#64 ∧ t.getReg .x9 = s.getReg .x9 - 8#64 ∧
      t.getReg .x11 = BitVec.ofNat 64 (r - P) ∧ t.getReg .x12 = BitVec.ofNat 64 ((r - P) / 2 ^ 64) ∧
      RegsPreserved [.x8, .x9, .x11, .x12, .x29] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have h := symRun_reloc uwDs uwDi (CodeAt.sub hc 25 7 (by decide)) s hpc (by simp [Result.obligs, uwDs.res, Oblig.all])
  have hs := u128_sub_eq hP hr
  simp only [show ∀ n, BitVec.ofNat 64 (n % 2 ^ 64) = BitVec.ofNat 64 n from fun n => BitVec.eq_of_toNat_eq (by simp)] at hs
  refine ⟨_, h, bv_reloc_off b _ _ _ (by simp [uwDs.res, E.eval]), rfl, sub_imm _ _ 18446744073709551608#64 (by decide), ?_, ?_,
    SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
  · simp only [SymState.toState_getReg, uwDs.res, RegFile.get, E.eval, BinOp.eval, h11, h7]
    exact hs.1
  · simp only [SymState.toState_getReg, uwDs.res, RegFile.get, E.eval, BinOp.eval, h11, h7, h12, h28]
    exact hs.2

theorem uwF_run (hpc : s.pc = b + BitVec.ofNat 64 (4 * 32)) : ∃ t, Steps image s 3 3 t ∧ t.pc = b + BitVec.ofNat 64 (4 * 35) ∧
    t.getReg .x10 = s.getReg .x11 ∧ t.getReg .x11 = s.getReg .x12 ∧ t.getReg .x12 = s.getReg .x15 ∧
    RegsPreserved [.x10, .x11, .x12] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have h := symRun_reloc uwFs uwFi (CodeAt.sub hc 32 3 (by decide)) s hpc (by simp [Result.obligs, uwFs.res, Oblig.all])
  exact ⟨_, h, bv_reloc_off b _ _ _ (by simp [uwFs.res, E.eval]), rfl, rfl, rfl, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩

theorem uwG_run (hpc : s.pc = b + BitVec.ofNat 64 (4 * 36)) : ∃ t, Steps image s 5 5 t ∧ t.pc = b + BitVec.ofNat 64 (4 * 41) ∧
    t.getReg .x19 = s.getReg .x12 ∧ t.getReg .x11 = s.getReg .x8 ∧ t.getReg .x13 = BitVec.ofNat 64 0x1260 ∧ t.getReg .x14 = BitVec.ofNat 64 11 ∧
    RegsPreserved [.x11, .x13, .x14, .x19] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have h := symRun_reloc uwGs uwGi (CodeAt.sub hc 36 5 (by decide)) s hpc (by simp [Result.obligs, uwGs.res, Oblig.all])
  exact ⟨_, h, bv_reloc_off b _ _ _ (by simp [uwGs.res, E.eval]), rfl, rfl, rfl, rfl, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩

theorem uwH_run (hpc : s.pc = b + BitVec.ofNat 64 (4 * 42)) : ∃ t, Steps image s 3 3 t ∧ t.pc = b + BitVec.ofNat 64 (4 * 45) ∧
    t.getReg .x10 = s.getReg .x19 ∧ t.getReg .x11 = s.getReg .x9 ∧ t.getReg .x14 = s.getReg .x18 ∧
    RegsPreserved [.x10, .x11, .x14] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have h := symRun_reloc uwHs uwHi (CodeAt.sub hc 42 3 (by decide)) s hpc (by simp [Result.obligs, uwHs.res, Oblig.all])
  exact ⟨_, h, bv_reloc_off b _ _ _ (by simp [uwHs.res, E.eval]), rfl, rfl, rfl, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩

theorem uwR_run (hpc : s.pc = b + BitVec.ofNat 64 (4 * 46)) {S : Nat} (hS : S % 8 = 0) (hS' : S + 48 ≤ MEMORY_BYTES) (h2 : s.getReg .x2 = BitVec.ofNat 64 S) :
    ∃ t, Steps image s 7 7 t ∧ t.pc = s.getMem (BitVec.ofNat 64 S) &&& ~~~1#64 ∧ t.getReg .x2 = BitVec.ofNat 64 (S + 48) ∧
      t.getReg .x8 = s.getMem (BitVec.ofNat 64 (S + 8)) ∧ t.getReg .x9 = s.getMem (BitVec.ofNat 64 (S + 16)) ∧
      t.getReg .x18 = s.getMem (BitVec.ofNat 64 (S + 24)) ∧ t.getReg .x19 = s.getMem (BitVec.ofNat 64 (S + 32)) ∧
      RegsPreserved [.x1, .x2, .x8, .x9, .x18, .x19] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have e : ∀ j, s.getReg .x2 + BitVec.ofNat 64 j = BitVec.ofNat 64 (S + j) := fun j => by rw [h2, ofNat_add]
  have h := symRun_reloc uwRs uwRi (CodeAt.sub hc 46 6 (by decide)) s hpc (by
    simp only [Result.obligs, uwRs.res, Oblig.all, Oblig.holds, Addr.eval, E.eval]
    exact ⟨by rw [e]; exact valid8 (by omega) (by omega), by rw [e]; exact valid8 (by omega) (by omega), by rw [e]; exact valid8 (by omega) (by omega),
      by rw [e]; exact valid8 (by omega) (by omega), by rw [e]; exact valid8 (by omega) (by omega)⟩)
  have h' := Steps.of_ret hc 52 rfl (uwRs.res.st.toState s (uwRs.res.pc.eval s + (b + BitVec.ofNat 64 (4 * 46) - 0x1000#64)))
    (bv_reloc_off b _ _ _ (by simp [uwRs.res, E.eval]))
  refine ⟨_, h.trans h', ?_, (MachineState.getReg_setPC).trans (e 48), (MachineState.getReg_setPC).trans (congrArg s.getMem (e 8)),
    (MachineState.getReg_setPC).trans (congrArg s.getMem (e 16)), (MachineState.getReg_setPC).trans (congrArg s.getMem (e 24)),
    (MachineState.getReg_setPC).trans (congrArg s.getMem (e 32)),
    fun r hr => (MachineState.getReg_setPC).trans (SymState.regsPreserved (clob := [.x1, .x2, .x8, .x9, .x18, .x19]) rfl s _ r hr), SymState.memEq_of_nil rfl s _⟩
  rw [← h2]; rfl
end

/-- Ranks of the words whose left half has sum `j`. -/
def sc (w g V j : Nat) : Nat := cntW w 11 j * cntW w g (V - j)

/-- The search for the sum of the left half. -/
theorem split_run {image : Image} {b : Word} (hc : CodeAt image b CODE_unrank_wots) {tbl w g V : Nat} (hw : w ≤ 54) (hg : g ≤ 11)
    (hV : V ≤ 445) (ht8 : tbl % 8 = 0) (htb : tbl ≤ 0x28000) : ∀ (fuel d r : Nat) (s : MachineState), s.pc = b + BitVec.ofNat 64 (4 * 18) →
    DpInMem s tbl w V → r < ∑ j ∈ Finset.range fuel, sc w g V (d + j) → r < 2 ^ 128 → d + fuel = V + 1 →
    s.getReg .x11 = BitVec.ofNat 64 r → s.getReg .x12 = BitVec.ofNat 64 (r / 2 ^ 64) →
    s.getReg .x8 = BitVec.ofNat 64 (ent tbl 11 d) → s.getReg .x9 = BitVec.ofNat 64 (ent tbl g (V - d)) →
    let x := find (sc w g V) fuel d r
    ∃ t k c, k ≤ 14 * (x.1 - d) + 7 ∧ c ≤ 20 * (x.1 - d) + 13 ∧ Steps image s k c t ∧
      t.pc = b + BitVec.ofNat 64 (4 * 32) ∧ t.getReg .x11 = BitVec.ofNat 64 x.2 ∧ t.getReg .x12 = BitVec.ofNat 64 (x.2 / 2 ^ 64) ∧
      t.getReg .x8 = BitVec.ofNat 64 (ent tbl 11 x.1) ∧ t.getReg .x9 = BitVec.ofNat 64 (ent tbl g (V - x.1)) ∧
      t.getReg .x15 = BitVec.ofNat 64 (cntW w g (V - x.1)) ∧
      RegsPreserved [.x5, .x7, .x8, .x9, .x11, .x12, .x15, .x28, .x29] s t ∧ ∀ a, t.getMem a = s.getMem a
  | 0, _, _, _, _, _, hr, _, _, _, _, _, _ => by simp at hr
  | fuel + 1, d, r, s, hpc, hdp, hr, hr128, hf, h11, h12, h8, h9 => by
    intro x
    have he : ent tbl 11 d + 16 < 2 ^ 24 ∧ ent tbl 11 d % 8 = 0 ∧ ent tbl g (V - d) + 16 < 2 ^ 24 ∧ ent tbl g (V - d) % 8 = 0 ∧ 8 ≤ ent tbl g (V - d) := by
      unfold ent; omega
    obtain ⟨t1, k1, c1, hk1, hc1, s1, p1, a7, a28, a15, r1, m1⟩ := cmp_run hc s hpc (x := cntW w 11 d) (y := cntW w g (V - d)) hr128
      (cnt_lt64 hw (by omega) _) (cnt_lt64 hw hg _) (by rw [h8]; exact valid8 (by omega) (by unfold MEMORY_BYTES; omega))
      (by rw [h9]; exact valid8 (by omega) (by unfold MEMORY_BYTES; omega)) (by rw [h8]; exact hdp 11 (by omega) d (by omega))
      (by rw [h9]; exact hdp g hg (V - d) (by omega)) h11 h12
    change t1.pc = if r < sc w g V d then _ else _ at p1
    by_cases hlt : r < sc w g V d
    · have hx : x = (d, r) := by simp only [x]; rw [find, if_pos hlt]
      rw [if_pos hlt] at p1
      rw [hx]
      exact ⟨t1, k1, c1, by omega, by omega, s1, p1, (r1 _ (by decide)).trans h11, (r1 _ (by decide)).trans h12, (r1 _ (by decide)).trans h8,
        (r1 _ (by decide)).trans h9, a15, r1.mono (by decide), m1⟩
    · have hx : x = find (sc w g V) fuel (d + 1) (r - sc w g V d) := by simp only [x]; rw [find, if_neg hlt]
      rw [if_neg hlt] at p1
      have hr' := sum_shift hr hlt
      have hfu : fuel ≠ 0 := by rintro rfl; simp at hr'
      have hsp := find_spec _ _ _ _ hr'
      rw [← hx] at hsp
      obtain ⟨t2, s2, p2, b8, b9, b11, b12, r2, m2⟩ := uwD_run hc t1 p1 (P := sc w g V d) (by omega) hr128 ((r1 _ (by decide)).trans h11)
        ((r1 _ (by decide)).trans h12) a7 a28
      rw [r1 .x8 (by decide), h8] at b8
      rw [r1 .x9 (by decide), h9, show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_sub (by omega) (by omega)] at b9
      have H := split_run hc hw hg hV ht8 htb fuel (d + 1) (r - sc w g V d) t2 p2 (fun i hi y hy => by rw [m2, m1]; exact hdp i hi y hy) hr' (by omega) (by omega)
        b11 b12 (b8.trans ((ofNat_add _ 8).trans (congrArg (BitVec.ofNat 64) (by unfold ent; omega))))
        (b9.trans (congrArg (BitVec.ofNat 64) (by unfold ent; omega)))
      rw [← hx] at H
      obtain ⟨t3, k3, c3, hk3, hc3, s3, p3, w11, w12, w8, w9, w15, r3, m3⟩ := H
      exact ⟨t3, _, _, by omega, by omega, (s1.trans s2).trans s3, p3, w11, w12, w8, w9, w15,
        (r1.trans r2 (c := [.x5, .x7, .x8, .x9, .x11, .x12, .x15, .x28, .x29]) (by decide) (by decide)).trans r3 (by decide) (by decide),
        fun a => by rw [m3, m2, m1]⟩

/-! ### VerifyV (44w `CODE_unrank_wotsV`) -/

namespace V
private def uwQ : List (BitVec 32) := CODE_unrank_wotsV.take 14
private def uwCmp : List (BitVec 32) := (CODE_unrank_wotsV.drop 14).take 7
private def uwD : List (BitVec 32) := (CODE_unrank_wotsV.drop 21).take 5
private def uwDivInit : List (BitVec 32) := (CODE_unrank_wotsV.drop 26).take 1
private def uwDivPre : List (BitVec 32) := (CODE_unrank_wotsV.drop 27).take 5
private def uwDivSub : List (BitVec 32) := (CODE_unrank_wotsV.drop 32).take 2
private def uwDivTail : List (BitVec 32) := (CODE_unrank_wotsV.drop 34).take 2
private def uwG : List (BitVec 32) := (CODE_unrank_wotsV.drop 36).take 3
private def uwH : List (BitVec 32) := (CODE_unrank_wotsV.drop 40).take 4
shrincs_block uwQs := symRun {} uwQ 0x1000#64 30
shrincs_block uwCmps := symRun {} uwCmp 0x1000#64 30
shrincs_block uwDs := symRun {} uwD 0x1000#64 30
shrincs_block uwDivInitS := symRun {} uwDivInit 0x1000#64 4
shrincs_block uwDivPreS := symRun {} uwDivPre 0x1000#64 10
shrincs_block uwDivSubS := symRun {} uwDivSub 0x1000#64 6
shrincs_block uwDivTailS := symRun {} uwDivTail 0x1000#64 6
shrincs_block uwGs := symRun {} uwG 0x1000#64 10
shrincs_block uwHs := symRun {} uwH 0x1000#64 10
private theorem uwQi : allPcIndep uwQ = true := rfl
private theorem uwCmpi : allPcIndep uwCmp = true := rfl
private theorem uwDi : allPcIndep uwD = true := rfl
private theorem uwDivIniti : allPcIndep uwDivInit = true := rfl
private theorem uwDivPrei : allPcIndep uwDivPre = true := rfl
private theorem uwDivSubi : allPcIndep uwDivSub = true := rfl
private theorem uwDivTaili : allPcIndep uwDivTail = true := rfl
private theorem uwGi : allPcIndep uwG = true := rfl
private theorem uwHi : allPcIndep uwH = true := rfl

theorem call_run {image : Image} {b : Word} {code : List (BitVec 32)} (hc : CodeAt image b code) (idx : Nat) {w : BitVec 32} {off : BitVec 21}
    (hw : code[idx]? = some w) (hd : decodeInstruction w = some (.base (.JAL .x1 off))) (s : MachineState) (hpc : s.pc = b + BitVec.ofNat 64 (4 * idx)) :
    ∃ t, Steps image s 1 1 t ∧ t.pc = b + BitVec.ofNat 64 (4 * idx) + signExtend21 off ∧ t.getReg .x1 = b + BitVec.ofNat 64 (4 * (idx + 1)) ∧
      RegsPreserved [.x1] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have hs := Steps.of_jal_ra ((CodeAt.fetch_at hc idx w hw s hpc).trans hd)
  refine ⟨_, hs, by rw [← hpc]; rfl, ?_, fun r hr => jal_getReg_ne _ _ _ (fun h => hr (by simp [h])), jal_getMem _ _ _⟩
  rw [jal_getReg_x1, hpc, BitVec.add_assoc, Nat.mul_succ]
  exact congrArg (b + ·) (ofNat_add _ 4)

section
private theorem uw_sub {image : Image} {b : Word} {code : List (BitVec 32)} (hc : CodeAt image b code)
    (hcb : code = CODE_unrank_wotsV) (i n : Nat) (tgt : List (BitVec 32))
    (h1 : i + n ≤ CODE_unrank_wotsV.length) (_h2 : (CODE_unrank_wotsV.drop i).take n = tgt)
    (h3 : (CODE_unrank_wotsV.drop i).take n = tgt) : CodeAt image (b + BitVec.ofNat 64 (4 * i)) tgt := by
  subst hcb; rw [← h3]; exact CodeAt.sub hc i n h1

variable {image : Image} {b : Word} {code : List (BitVec 32)} (hc : CodeAt image b code) (hcb : code = CODE_unrank_wotsV) (s : MachineState)
include hc hcb

/-- Entry: the return address goes to `t6`, the two table pointers to `a6`/`a7`, the right length to `t5`, the rank to `a0`/`a5`. -/
theorem uwQ_run (hpc : s.pc = b) {l : Nat} (hl : l < 4) {m : Word} (hm : MetaAt s m l) (hm8 : m.toNat % 8 = 0)
    (hmhi : m.toNat + 128 ≤ MEMORY_BYTES) (h9 : s.getReg .x9 = m) : ∃ t, Steps image s 14 14 t ∧ t.pc = b + BitVec.ofNat 64 (4 * 14) ∧
    t.getReg .x16 = BitVec.ofNat 64 (ent (dpA l) 11 0) ∧ t.getReg .x17 = BitVec.ofNat 64 (ent (dpA l) (htRight l) (htV l)) ∧
    t.getReg .x30 = BitVec.ofNat 64 (htRight l) ∧ t.getReg .x31 = s.getReg .x1 ∧ t.getReg .x10 = s.getReg .x30 ∧ t.getReg .x15 = s.getReg .x29 ∧
    RegsPreserved [.x5, .x6, .x10, .x15, .x16, .x17, .x30, .x31] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have g1 : s.getMem (m + 96#64) = BitVec.ofNat 64 (dpA l) := hm.get (i := 12) hl (by decide)
  have g2 : s.getMem (m + 24#64) = BitVec.ofNat 64 (htL l) := hm.get (i := 3) hl (by decide)
  have g3 : s.getMem (m + 40#64) = BitVec.ofNat 64 (htV l) := hm.get (i := 5) hl (by decide)
  have v : ∀ j, j % 8 = 0 → j < 128 → accessValid (m + BitVec.ofNat 64 j) 8 = true := fun j hj hj' => by
    unfold MEMORY_BYTES at hmhi
    have : (m + BitVec.ofNat 64 j).toNat = m.toNat + j := by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    exact accessValid_of_nat _ 8 (by rw [this]; unfold MEMORY_BYTES; omega) (by rw [this]; omega)
  have h := symRun_reloc uwQs uwQi (by have h := uw_sub hc hcb 0 14 uwQ (by decide) rfl rfl; rwa [show b + BitVec.ofNat 64 (4 * 0) = b from BitVec.add_zero b] at h) s hpc (by
    simp only [Result.obligs, uwQs.res, Oblig.all, Oblig.holds, Addr.eval, E.eval, h9]
    exact ⟨v 40 (by decide) (by decide), v 24 (by decide) (by decide), v 96 (by decide) (by decide)⟩)
  refine ⟨_, h, bv_reloc_eq b _ _ rfl, ?_, ?_, ?_, rfl, rfl, rfl, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩ <;>
    simp only [SymState.toState_getReg, uwQs.res, RegFile.get, E.eval, BinOp.eval, h9, g1, g2, g3] <;> clear h g1 g2 g3 hm <;>
    interval_cases l <;> decide

/-- One comparison of the word number `r` with the block size `x * y` via `sltu; add; bltu`. -/
theorem cmp_run (hpc : s.pc = b + BitVec.ofNat 64 (4 * 14)) {r x y : Nat} (hr : r < 2 ^ 128) (hx : x < 2 ^ 64) (hy : y < 2 ^ 64)
    (v8 : accessValid (s.getReg .x16) 8 = true) (v9 : accessValid (s.getReg .x17) 8 = true)
    (h8 : s.getMem (s.getReg .x16) = BitVec.ofNat 64 x) (h9 : s.getMem (s.getReg .x17) = BitVec.ofNat 64 y)
    (h10 : s.getReg .x10 = BitVec.ofNat 64 r) (h15 : s.getReg .x15 = BitVec.ofNat 64 (r / 2 ^ 64)) :
    ∃ t k c, k ≤ 7 ∧ c ≤ 13 ∧ Steps image s k c t ∧ t.pc = (if r < x * y then b + BitVec.ofNat 64 (4 * 26) else b + BitVec.ofNat 64 (4 * 21)) ∧
      t.getReg .x7 = BitVec.ofNat 64 (x * y) ∧
      t.getReg .x29 = BitVec.ofNat 64 (x * y / 2 ^ 64 + if r % 2 ^ 64 < x * y % 2 ^ 64 then 1 else 0) ∧
      t.getReg .x12 = BitVec.ofNat 64 y ∧
      RegsPreserved [.x5, .x7, .x12, .x28, .x29] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have hP : x * y ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) := Nat.mul_le_mul (by omega) (by omega)
  have hP_hi : x * y / 2 ^ 64 ≤ 2 ^ 64 - 2 := by
    have : (2 ^ 64 - 1) * (2 ^ 64 - 1) < (2 ^ 64 - 1) * 2 ^ 64 := by
      exact Nat.mul_lt_mul_of_pos_left (by decide) (by decide)
    omega
  have hborrow_lt : x * y / 2 ^ 64 + (if r % 2 ^ 64 < x * y % 2 ^ 64 then 1 else 0) < 2 ^ 64 := by split_ifs <;> omega
  have e7 : BitVec.ofNat 64 x * BitVec.ofNat 64 y = BitVec.ofNat 64 (x * y) := bv_ofNat_mul x y
  have e28 : rv64_mulhu (BitVec.ofNat 64 x) (BitVec.ofNat 64 y) = BitVec.ofNat 64 (x * y / 2 ^ 64) := by
    apply BitVec.eq_of_toNat_eq
    rw [rv64_mulhu_toNat, bv_ofNat_toNat_of_lt hx, bv_ofNat_toNat_of_lt hy, bv_ofNat_toNat_of_lt (by omega)]
  have esltu : (if (BitVec.ofNat 64 r).ult (BitVec.ofNat 64 (x * y)) = true then (1 : Word) else 0) =
      BitVec.ofNat 64 (if r % 2 ^ 64 < x * y % 2 ^ 64 then 1 else 0) := by
    simp only [BitVec.ult, BitVec.toNat_ofNat, decide_eq_true_eq]
    split_ifs <;> rfl
  have e29 : BitVec.ofNat 64 (x * y / 2 ^ 64) +
      (if (BitVec.ofNat 64 r).ult (BitVec.ofNat 64 (x * y)) = true then (1 : Word) else 0) =
      BitVec.ofNat 64 (x * y / 2 ^ 64 + if r % 2 ^ 64 < x * y % 2 ^ 64 then 1 else 0) := by
    rw [esltu, ← BitVec.ofNat_add]
  have h := symRun_reloc uwCmps uwCmpi (uw_sub hc hcb 14 7 uwCmp (by decide) rfl rfl) s hpc
    (by simpa [Result.obligs, uwCmps.res, Oblig.all, Oblig.holds, Addr.eval, E.eval] using ⟨v9, v8⟩)
  set t := uwCmps.res.st.toState s (uwCmps.res.pc.eval s + ((b + BitVec.ofNat 64 (4 * 14)) - 0x1000#64)) with ht
  have g7 : t.getReg .x7 = BitVec.ofNat 64 (x * y) := by
    simp only [ht, SymState.toState_getReg, uwCmps.res, RegFile.get, E.eval, BinOp.eval, h8, h9]; exact e7
  have g12 : t.getReg .x12 = BitVec.ofNat 64 y := by
    simp only [ht, SymState.toState_getReg, uwCmps.res, RegFile.get, E.eval, h9]
  have g29 : t.getReg .x29 = BitVec.ofNat 64 (x * y / 2 ^ 64 + if r % 2 ^ 64 < x * y % 2 ^ 64 then 1 else 0) := by
    simp only [ht, SymState.toState_getReg, uwCmps.res, RegFile.get, E.eval, BinOp.eval, h8, h9, h10, e7, e28]; exact e29
  have hiff : r / 2 ^ 64 < x * y / 2 ^ 64 + (if r % 2 ^ 64 < x * y % 2 ^ 64 then 1 else 0) ↔ r < x * y := by
    split_ifs <;> omega
  have hpc_t : t.pc = if r < x * y then b + BitVec.ofNat 64 (4 * 26) else b + BitVec.ofNat 64 (4 * 21) := by
    simp only [ht, SymState.toState_pc, uwCmps.res, E.eval, BinOp.eval, CmpOp.eval, h8, h9, h10, h15, e7, e28]
    rw [e29, ofNat_ult (by omega) hborrow_lt]
    simp only [decide_eq_true_eq, hiff]
    split_ifs <;> exact bv_reloc_off b _ _ _ rfl
  refine ⟨t, uwCmps.res.steps, uwCmps.res.cycles, by decide, by decide, h, hpc_t, g7, g29, g12,
    SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩

theorem uwD_run (hpc : s.pc = b + BitVec.ofNat 64 (4 * 21)) {r P : Nat} (hP : P ≤ r) (hr : r < 2 ^ 128)
    (h10 : s.getReg .x10 = BitVec.ofNat 64 r) (h15 : s.getReg .x15 = BitVec.ofNat 64 (r / 2 ^ 64))
    (h7 : s.getReg .x7 = BitVec.ofNat 64 P)
    (h29 : s.getReg .x29 = BitVec.ofNat 64 (P / 2 ^ 64 + if r % 2 ^ 64 < P % 2 ^ 64 then 1 else 0)) :
    ∃ t, Steps image s 5 5 t ∧ t.pc = b + BitVec.ofNat 64 (4 * 14) ∧ t.getReg .x16 = s.getReg .x16 + 8#64 ∧ t.getReg .x17 = s.getReg .x17 - 8#64 ∧
      t.getReg .x10 = BitVec.ofNat 64 (r - P) ∧ t.getReg .x15 = BitVec.ofNat 64 ((r - P) / 2 ^ 64) ∧
      RegsPreserved [.x16, .x17, .x10, .x15] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have h := symRun_reloc uwDs uwDi (uw_sub hc hcb 21 5 uwD (by decide) rfl rfl) s hpc (by simp [Result.obligs, uwDs.res, Oblig.all])
  have hs := u128_sub_eq hP hr
  simp only [show ∀ n, BitVec.ofNat 64 (n % 2 ^ 64) = BitVec.ofNat 64 n from fun n => BitVec.eq_of_toNat_eq (by simp)] at hs
  refine ⟨_, h, bv_reloc_off b _ _ _ (by simp [uwDs.res, E.eval]), rfl, sub_imm _ _ 18446744073709551608#64 (by decide), ?_, ?_,
    SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
  · simp only [SymState.toState_getReg, uwDs.res, RegFile.get, E.eval, BinOp.eval, h10, h7]
    exact hs.1
  · simp only [SymState.toState_getReg, uwDs.res, RegFile.get, E.eval, BinOp.eval, h15, h29]
    have hhi_sub : r / 2 ^ 64 - (P / 2 ^ 64 + if r % 2 ^ 64 < P % 2 ^ 64 then 1 else 0) = (r - P) / 2 ^ 64 := by
      split_ifs <;> omega
    have hle_hi : P / 2 ^ 64 + (if r % 2 ^ 64 < P % 2 ^ 64 then 1 else 0) ≤ r / 2 ^ 64 := by split_ifs <;> omega
    rw [bv_ofNat_sub hle_hi (by omega), hhi_sub]

/-- 64-bit restoring division loop on `(x15, x10) / x12` (assuming `x15 < x12 < 2^63`). -/
private theorem div_loop (d : Nat) (hd0 : 0 < d) (hd63 : d < 2 ^ 63) :
    ∀ (rem : Nat), rem < 64 →
    ∀ (r q hiB : Nat) (st : MachineState),
      r < d → q < 2 ^ (63 - rem) → hiB < 2 ^ (rem + 1) →
      st.pc = b + BitVec.ofNat 64 (4 * 27) →
      st.getReg .x15 = BitVec.ofNat 64 r →
      st.getReg .x7 = BitVec.ofNat 64 (rem + 1) →
      st.getReg .x10 = BitVec.ofNat 64 (hiB * 2 ^ (63 - rem) + q) →
      st.getReg .x12 = BitVec.ofNat 64 d →
      let val := r * 2 ^ (rem + 1) + hiB
      ∃ t k cyc, k ≤ 9 * (rem + 1) ∧ cyc ≤ 9 * (rem + 1) ∧
        Steps image st k cyc t ∧
        t.pc = b + BitVec.ofNat 64 (4 * 36) ∧
        t.getReg .x15 = BitVec.ofNat 64 (val % d) ∧
        t.getReg .x10 = BitVec.ofNat 64 (q * 2 ^ (rem + 1) + val / d) ∧
        RegsPreserved [.x7, .x10, .x15, .x28] st t ∧
        ∀ a, t.getMem a = st.getMem a := by
  have hd64 : d < 2 ^ 64 := by omega
  intro rem
  induction rem with
  | zero =>
    intro _ r q hiB st hr hq hhiB hpc hx15 hx7 hx10 hx12
    have hx10_lt : hiB * 2 ^ 63 + q < 2 ^ 64 := by omega
    have hbit_eq : BitVec.ofNat 64 (hiB * 2 ^ 63 + q) >>> 63 = BitVec.ofNat 64 hiB := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight, bv_ofNat_toNat_of_lt hx10_lt, bv_ofNat_toNat_of_lt (by omega), Nat.shiftRight_eq_div_pow]
      omega
    have hshl_eq : BitVec.ofNat 64 (hiB * 2 ^ 63 + q) <<< 1 = BitVec.ofNat 64 (2 * q) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, pow_one, bv_ofNat_toNat_of_lt hx10_lt, bv_ofNat_toNat_of_lt (by omega)]
      have : (hiB * 2 ^ 63 + q) * 2 = 2 * q + hiB * 2 ^ 64 := by ring
      rw [this, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
    have hr1_lt : 2 * r + hiB < 2 ^ 64 := by omega
    have hr1_bv : (BitVec.ofNat 64 r <<< 1) ||| BitVec.ofNat 64 hiB = BitVec.ofNat 64 (2 * r + hiB) := by
      rw [BitVec.or_comm, bv_or_shift_eq_add (by omega) (by decide) (by omega)]; congr 1; ring
    have hstPre := symRun_reloc uwDivPreS uwDivPrei (uw_sub hc hcb 27 5 uwDivPre (by decide) rfl rfl) st hpc
      (by simp [Result.obligs, uwDivPreS.res, Oblig.all])
    set u1 := uwDivPreS.res.st.toState st _ with hu1
    have hr1 : RegsPreserved [.x10, .x15, .x28] st u1 := SymState.regsPreserved (st := uwDivPreS.res.st) rfl st (uwDivPreS.res.pc.eval st + ((b + BitVec.ofNat 64 (4 * 27)) - 0x1000#64))
    have hm1 := SymState.memEq_of_nil (st := uwDivPreS.res.st) rfl st (uwDivPreS.res.pc.eval st + ((b + BitVec.ofNat 64 (4 * 27)) - 0x1000#64))
    set v := 2 * r + hiB
    have hu1_15 : u1.getReg .x15 = BitVec.ofNat 64 v := by
      simp only [hu1, SymState.toState_getReg, uwDivPreS.res, RegFile.get, E.eval, BinOp.eval, hx15, hx10,
        show (1#64 : Word).toNat % 64 = 1 from rfl, show (63#64 : Word).toNat % 64 = 63 from rfl, hbit_eq]
      exact hr1_bv
    have hu1_10 : u1.getReg .x10 = BitVec.ofNat 64 (2 * q) := by
      simp only [hu1, SymState.toState_getReg, uwDivPreS.res, RegFile.get, E.eval, BinOp.eval, hx10,
        show (1#64 : Word).toNat % 64 = 1 from rfl]
      exact hshl_eq
    have hu1_7 : u1.getReg .x7 = 1#64 := (hr1 .x7 (by decide)).trans hx7
    have hu1_12 : u1.getReg .x12 = BitVec.ofNat 64 d := (hr1 .x12 (by decide)).trans hx12
    have hreach : ∃ u2 k2, k2 ≤ 2 ∧ Steps image u1 k2 k2 u2 ∧ u2.pc = b + BitVec.ofNat 64 (4 * 34) ∧
        u2.getReg .x15 = BitVec.ofNat 64 (v % d) ∧ u2.getReg .x10 = BitVec.ofNat 64 (2 * q + v / d) ∧
        u2.getReg .x7 = 1#64 ∧ RegsPreserved [.x10, .x15] u1 u2 ∧ ∀ a, u2.getMem a = u1.getMem a := by
      by_cases hvd : v < d
      · have hcmp : (BitVec.ofNat 64 v).ult (BitVec.ofNat 64 d) = true := by
          simp [BitVec.ult, bv_ofNat_toNat_of_lt hr1_lt, bv_ofNat_toNat_of_lt hd64, hvd]
        have hu1pc : u1.pc = b + BitVec.ofNat 64 (4 * 34) := by
          simp only [hu1, SymState.toState_pc, uwDivPreS.res, E.eval, BinOp.eval, CmpOp.eval,
            hx15, hx10, hx12, show (1#64 : Word).toNat % 64 = 1 from rfl,
            show (63#64 : Word).toNat % 64 = 63 from rfl, hbit_eq, hr1_bv, hcmp, ↓reduceIte]
          exact bv_reloc_off b _ _ _ rfl
        exact ⟨u1, 0, by omega, Steps.refl u1, hu1pc, by rw [hu1_15, Nat.mod_eq_of_lt hvd],
          by rw [hu1_10, Nat.div_eq_of_lt hvd, Nat.add_zero], hu1_7, RegsPreserved.refl _ _, fun _ => rfl⟩
      · have hcmp : (BitVec.ofNat 64 v).ult (BitVec.ofNat 64 d) = false := by
          simp [BitVec.ult, bv_ofNat_toNat_of_lt hr1_lt, bv_ofNat_toNat_of_lt hd64]; omega
        have hu1pc : u1.pc = b + BitVec.ofNat 64 (4 * 32) := by
          simp only [hu1, SymState.toState_pc, uwDivPreS.res, E.eval, BinOp.eval, CmpOp.eval,
            hx15, hx10, hx12, show (1#64 : Word).toNat % 64 = 1 from rfl,
            show (63#64 : Word).toNat % 64 = 63 from rfl, hbit_eq, hr1_bv, hcmp, Bool.false_eq_true, ↓reduceIte]
          exact bv_reloc_off b _ _ _ rfl
        have hstS := symRun_reloc uwDivSubS uwDivSubi (uw_sub hc hcb 32 2 uwDivSub (by decide) rfl rfl) u1 hu1pc
          (by simp [Result.obligs, uwDivSubS.res, Oblig.all])
        set u2 := uwDivSubS.res.st.toState u1 _ with hu2
        have hvd_div : v / d = 1 := by
          have : v < 2 * d := by omega
          exact Nat.div_eq_of_lt_le (by omega) (by omega)
        have hvd_mod : v % d = v - d := by
          have := (Nat.div_add_mod v d).symm; rw [hvd_div] at this; omega
        refine ⟨u2, 2, le_rfl, hstS, ?_, ?_, ?_, ?_, SymState.regsPreserved rfl u1 _, SymState.memEq_of_nil rfl u1 _⟩
        · simp only [hu2, SymState.toState_pc, uwDivSubS.res, E.eval]; exact bv_reloc_off b _ _ _ rfl
        · simp only [hu2, SymState.toState_getReg, uwDivSubS.res, RegFile.get, E.eval, BinOp.eval, hu1_15, hu1_12]
          rw [bv_ofNat_sub (by omega) hr1_lt, hvd_mod]
        · simp only [hu2, SymState.toState_getReg, uwDivSubS.res, RegFile.get, E.eval, BinOp.eval, hu1_10, hvd_div]
          have hor : (BitVec.ofNat 64 (2 * q) ||| 1#64 : Word) = BitVec.ofNat 64 (2 * q + 1) := by
            have := bv_or_shift_eq_add (a := 1) (b := q) (k := 1) (by decide) (by decide) (by omega)
            rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, BitVec.or_comm,
              show BitVec.ofNat 64 q <<< 1 = BitVec.ofNat 64 (2 * q) by
                apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, pow_one, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]; omega] at this
            rw [this]; congr 1; ring
          exact hor
        · exact (SymState.regsPreserved (clob := [.x10, .x15]) (st := uwDivSubS.res.st) rfl u1 _ .x7 (by decide)).trans hu1_7
    obtain ⟨u2, k2, hk2, hst2, hu2pc, hu2_15, hu2_10, hu2_7, hr2, hm2⟩ := hreach
    have hstT := symRun_reloc uwDivTailS uwDivTaili (uw_sub hc hcb 34 2 uwDivTail (by decide) rfl rfl) u2 hu2pc
      (by simp [Result.obligs, uwDivTailS.res, Oblig.all])
    set t := uwDivTailS.res.st.toState u2 _ with ht
    have hr3 := SymState.regsPreserved (clob := [.x7]) (st := uwDivTailS.res.st) rfl u2 (uwDivTailS.res.pc.eval u2 + ((b + BitVec.ofNat 64 (4 * 34)) - 0x1000#64))
    have hm3 := SymState.memEq_of_nil (st := uwDivTailS.res.st) rfl u2 (uwDivTailS.res.pc.eval u2 + ((b + BitVec.ofNat 64 (4 * 34)) - 0x1000#64))
    have htpc : t.pc = b + BitVec.ofNat 64 (4 * 36) := by
      simp only [ht, SymState.toState_pc, uwDivTailS.res, E.eval, BinOp.eval, CmpOp.eval, hu2_7]
      exact bv_reloc_off b _ _ _ rfl
    refine ⟨t, 5 + k2 + 2, 5 + k2 + 2, by omega, by omega, (hstPre.trans hst2).trans hstT, htpc, ?_, ?_,
      (hr1.trans hr2 (c := [.x7, .x10, .x15, .x28]) (by decide) (by decide)).trans hr3 (fun _ h => h) (by decide),
      fun a => by rw [hm3, hm2, hm1]⟩
    · rw [hr3 .x15 (by decide), hu2_15, show v = r * 2 ^ (0 + 1) + hiB by simp only [v]; ring]
    · rw [hr3 .x10 (by decide), hu2_10, show v = r * 2 ^ (0 + 1) + hiB by simp only [v]; ring, show 2 * q = q * 2 ^ (0 + 1) by ring]
  | succ rem ih =>
    intro hrem r q hiB st hr hq hhiB hpc hx15 hx7 hx10 hx12
    have hpow_hi : (2 : Nat) ^ (63 - rem) = 2 * 2 ^ (63 - (rem + 1)) := by
      rw [show 63 - rem = (63 - (rem + 1)) + 1 by omega, pow_succ]; ring
    have hpow_split : 2 ^ (rem + 1) * 2 ^ (63 - (rem + 1)) = 2 ^ 63 := by
      rw [← pow_add, show (rem + 1) + (63 - (rem + 1)) = 63 by omega]
    set bbit := hiB / 2 ^ (rem + 1)
    set hiB' := hiB % 2 ^ (rem + 1)
    have hhiB2 : hiB < 2 ^ (rem + 2) := hhiB
    have hb_lt : bbit < 2 := by
      apply Nat.div_lt_of_lt_mul; rw [show 2 ^ (rem + 1) * 2 = 2 ^ (rem + 2) by rw [pow_succ, pow_succ]; ring]; exact hhiB2
    have hhiB'_lt : hiB' < 2 ^ (rem + 1) := Nat.mod_lt _ (by positivity)
    have hhiB_eq : hiB = bbit * 2 ^ (rem + 1) + hiB' := by
      have := (Nat.div_add_mod hiB (2 ^ (rem + 1))).symm; rw [Nat.mul_comm] at this; exact this
    have hx10_lt : hiB * 2 ^ (63 - (rem + 1)) + q < 2 ^ 64 := by
      have h1 : hiB * 2 ^ (63 - (rem + 1)) + q < (hiB + 1) * 2 ^ (63 - (rem + 1)) := by
        rw [Nat.add_mul, Nat.one_mul]; omega
      have h2 : (hiB + 1) * 2 ^ (63 - (rem + 1)) ≤ 2 ^ (rem + 2) * 2 ^ (63 - (rem + 1)) := Nat.mul_le_mul_right _ (by omega)
      have h3 : 2 ^ (rem + 2) * 2 ^ (63 - (rem + 1)) = 2 ^ 64 := by rw [← pow_add]; congr 1; omega
      omega
    have hbit_eq : BitVec.ofNat 64 (hiB * 2 ^ (63 - (rem + 1)) + q) >>> 63 = BitVec.ofNat 64 bbit := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight, bv_ofNat_toNat_of_lt hx10_lt, bv_ofNat_toNat_of_lt (by omega), Nat.shiftRight_eq_div_pow]
      have h1 : hiB * 2 ^ (63 - (rem + 1)) + q = bbit * 2 ^ 63 + (hiB' * 2 ^ (63 - (rem + 1)) + q) := by
        rw [hhiB_eq]; calc
          (bbit * 2 ^ (rem + 1) + hiB') * 2 ^ (63 - (rem + 1)) + q
            = bbit * (2 ^ (rem + 1) * 2 ^ (63 - (rem + 1))) + (hiB' * 2 ^ (63 - (rem + 1)) + q) := by ring
          _ = bbit * 2 ^ 63 + (hiB' * 2 ^ (63 - (rem + 1)) + q) := by rw [hpow_split]
      have hrem_lt : hiB' * 2 ^ (63 - (rem + 1)) + q < 2 ^ 63 := by
        have h1' : hiB' * 2 ^ (63 - (rem + 1)) + q < (hiB' + 1) * 2 ^ (63 - (rem + 1)) := by rw [Nat.add_mul, Nat.one_mul]; omega
        have h2' : (hiB' + 1) * 2 ^ (63 - (rem + 1)) ≤ 2 ^ (rem + 1) * 2 ^ (63 - (rem + 1)) := Nat.mul_le_mul_right _ (by omega)
        omega
      rw [h1, Nat.add_comm (bbit * 2 ^ 63), Nat.add_mul_div_right _ _ (by positivity), Nat.div_eq_of_lt hrem_lt, Nat.zero_add]
    have hshl_lt : hiB' * 2 ^ (63 - rem) + 2 * q < 2 ^ 64 := by
      have h1 : hiB' * 2 ^ (63 - rem) + 2 * q < (hiB' + 1) * 2 ^ (63 - rem) := by rw [Nat.add_mul, Nat.one_mul, hpow_hi]; omega
      have h2 : (hiB' + 1) * 2 ^ (63 - rem) ≤ 2 ^ (rem + 1) * 2 ^ (63 - rem) := Nat.mul_le_mul_right _ (by omega)
      have h3 : 2 ^ (rem + 1) * 2 ^ (63 - rem) = 2 ^ 64 := by rw [← pow_add]; congr 1; omega
      omega
    have hshl_eq : BitVec.ofNat 64 (hiB * 2 ^ (63 - (rem + 1)) + q) <<< 1 = BitVec.ofNat 64 (hiB' * 2 ^ (63 - rem) + 2 * q) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, pow_one, bv_ofNat_toNat_of_lt hx10_lt, bv_ofNat_toNat_of_lt hshl_lt]
      have h1 : (hiB * 2 ^ (63 - (rem + 1)) + q) * 2 = (hiB' * 2 ^ (63 - rem) + 2 * q) + bbit * 2 ^ 64 := by
        rw [hhiB_eq, hpow_hi]; calc
          ((bbit * 2 ^ (rem + 1) + hiB') * 2 ^ (63 - (rem + 1)) + q) * 2
            = hiB' * (2 * 2 ^ (63 - (rem + 1))) + 2 * q + bbit * (2 * (2 ^ (rem + 1) * 2 ^ (63 - (rem + 1)))) := by ring
          _ = hiB' * (2 * 2 ^ (63 - (rem + 1))) + 2 * q + bbit * 2 ^ 64 := by rw [hpow_split]; ring
      rw [h1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hshl_lt]
    have hr1_lt : 2 * r + bbit < 2 ^ 64 := by omega
    have hr1_bv : (BitVec.ofNat 64 r <<< 1) ||| BitVec.ofNat 64 bbit = BitVec.ofNat 64 (2 * r + bbit) := by
      rw [BitVec.or_comm, bv_or_shift_eq_add (by omega) (by decide) (by omega)]; congr 1; ring
    have hstPre := symRun_reloc uwDivPreS uwDivPrei (uw_sub hc hcb 27 5 uwDivPre (by decide) rfl rfl) st hpc
      (by simp [Result.obligs, uwDivPreS.res, Oblig.all])
    set u1 := uwDivPreS.res.st.toState st _ with hu1
    have hr1 : RegsPreserved [.x10, .x15, .x28] st u1 := SymState.regsPreserved (st := uwDivPreS.res.st) rfl st (uwDivPreS.res.pc.eval st + ((b + BitVec.ofNat 64 (4 * 27)) - 0x1000#64))
    have hm1 := SymState.memEq_of_nil (st := uwDivPreS.res.st) rfl st (uwDivPreS.res.pc.eval st + ((b + BitVec.ofNat 64 (4 * 27)) - 0x1000#64))
    set v := 2 * r + bbit
    have hu1_15 : u1.getReg .x15 = BitVec.ofNat 64 v := by
      simp only [hu1, SymState.toState_getReg, uwDivPreS.res, RegFile.get, E.eval, BinOp.eval, hx15, hx10,
        show (1#64 : Word).toNat % 64 = 1 from rfl, show (63#64 : Word).toNat % 64 = 63 from rfl, hbit_eq]
      exact hr1_bv
    have hu1_10 : u1.getReg .x10 = BitVec.ofNat 64 (hiB' * 2 ^ (63 - rem) + 2 * q) := by
      simp only [hu1, SymState.toState_getReg, uwDivPreS.res, RegFile.get, E.eval, BinOp.eval, hx10,
        show (1#64 : Word).toNat % 64 = 1 from rfl]
      exact hshl_eq
    have hu1_7 : u1.getReg .x7 = BitVec.ofNat 64 (rem + 2) := (hr1 .x7 (by decide)).trans hx7
    have hu1_12 : u1.getReg .x12 = BitVec.ofNat 64 d := (hr1 .x12 (by decide)).trans hx12
    have hstep_math :
        let r' := v % d; let q' := 2 * q + v / d
        let val' := r' * 2 ^ (rem + 1) + hiB'; let val := r * 2 ^ (rem + 2) + hiB
        val' % d = val % d ∧ q' * 2 ^ (rem + 1) + val' / d = q * 2 ^ (rem + 2) + val / d := by
      intro r' q' val' val
      have hval_eq : val = (v / d) * 2 ^ (rem + 1) * d + val' := by
        simp only [val, val', r']
        have hvd := (Nat.div_add_mod v d).symm
        have hpow2 : (2 : Nat) ^ (rem + 2) = 2 * 2 ^ (rem + 1) := by rw [pow_succ]; ring
        rw [hpow2, hhiB_eq]
        have hvdef : 2 * r + bbit = v := rfl
        calc r * (2 * 2 ^ (rem + 1)) + (bbit * 2 ^ (rem + 1) + hiB')
            = (2 * r + bbit) * 2 ^ (rem + 1) + hiB' := by ring
          _ = (d * (v / d) + v % d) * 2 ^ (rem + 1) + hiB' := by rw [hvdef, ← hvd]
          _ = (v / d) * 2 ^ (rem + 1) * d + (v % d * 2 ^ (rem + 1) + hiB') := by ring
      refine ⟨by rw [hval_eq, Nat.add_comm _ val', Nat.add_mul_mod_self_right], ?_⟩
      rw [hval_eq, Nat.add_comm _ val', Nat.add_mul_div_right _ _ hd0]
      simp only [q']; rw [show (2 : Nat) ^ (rem + 2) = 2 * 2 ^ (rem + 1) by rw [pow_succ]; ring]; ring
    have hreach : ∃ u2 k2, k2 ≤ 2 ∧ Steps image u1 k2 k2 u2 ∧ u2.pc = b + BitVec.ofNat 64 (4 * 34) ∧
        u2.getReg .x15 = BitVec.ofNat 64 (v % d) ∧
        u2.getReg .x10 = BitVec.ofNat 64 (hiB' * 2 ^ (63 - rem) + (2 * q + v / d)) ∧
        u2.getReg .x7 = BitVec.ofNat 64 (rem + 2) ∧ u2.getReg .x12 = BitVec.ofNat 64 d ∧
        RegsPreserved [.x10, .x15] u1 u2 ∧ ∀ a, u2.getMem a = u1.getMem a := by
      by_cases hvd : v < d
      · have hcmp : (BitVec.ofNat 64 v).ult (BitVec.ofNat 64 d) = true := by
          simp [BitVec.ult, bv_ofNat_toNat_of_lt hr1_lt, bv_ofNat_toNat_of_lt hd64, hvd]
        have hu1pc : u1.pc = b + BitVec.ofNat 64 (4 * 34) := by
          simp only [hu1, SymState.toState_pc, uwDivPreS.res, E.eval, BinOp.eval, CmpOp.eval,
            hx15, hx10, hx12, show (1#64 : Word).toNat % 64 = 1 from rfl,
            show (63#64 : Word).toNat % 64 = 63 from rfl, hbit_eq, hr1_bv, hcmp, ↓reduceIte]
          exact bv_reloc_off b _ _ _ rfl
        exact ⟨u1, 0, by omega, Steps.refl u1, hu1pc, by rw [hu1_15, Nat.mod_eq_of_lt hvd],
          by rw [hu1_10, Nat.div_eq_of_lt hvd, Nat.add_zero], hu1_7, hu1_12, RegsPreserved.refl _ _, fun _ => rfl⟩
      · have hcmp : (BitVec.ofNat 64 v).ult (BitVec.ofNat 64 d) = false := by
          simp [BitVec.ult, bv_ofNat_toNat_of_lt hr1_lt, bv_ofNat_toNat_of_lt hd64]; omega
        have hu1pc : u1.pc = b + BitVec.ofNat 64 (4 * 32) := by
          simp only [hu1, SymState.toState_pc, uwDivPreS.res, E.eval, BinOp.eval, CmpOp.eval,
            hx15, hx10, hx12, show (1#64 : Word).toNat % 64 = 1 from rfl,
            show (63#64 : Word).toNat % 64 = 63 from rfl, hbit_eq, hr1_bv, hcmp, Bool.false_eq_true, ↓reduceIte]
          exact bv_reloc_off b _ _ _ rfl
        have hstS := symRun_reloc uwDivSubS uwDivSubi (uw_sub hc hcb 32 2 uwDivSub (by decide) rfl rfl) u1 hu1pc
          (by simp [Result.obligs, uwDivSubS.res, Oblig.all])
        set u2 := uwDivSubS.res.st.toState u1 _ with hu2
        have hrS := SymState.regsPreserved (clob := [.x10, .x15]) (st := uwDivSubS.res.st) rfl u1 (uwDivSubS.res.pc.eval u1 + ((b + BitVec.ofNat 64 (4 * 32)) - 0x1000#64))
        have hvd_div : v / d = 1 := Nat.div_eq_of_lt_le (by omega) (by omega)
        have hvd_mod : v % d = v - d := by have := (Nat.div_add_mod v d).symm; rw [hvd_div] at this; omega
        refine ⟨u2, 2, le_rfl, hstS, ?_, ?_, ?_, (hrS .x7 (by decide)).trans hu1_7, (hrS .x12 (by decide)).trans hu1_12,
          hrS, SymState.memEq_of_nil rfl u1 _⟩
        · simp only [hu2, SymState.toState_pc, uwDivSubS.res, E.eval]; exact bv_reloc_off b _ _ _ rfl
        · simp only [hu2, SymState.toState_getReg, uwDivSubS.res, RegFile.get, E.eval, BinOp.eval, hu1_15, hu1_12]
          rw [bv_ofNat_sub (by omega) hr1_lt, hvd_mod]
        · simp only [hu2, SymState.toState_getReg, uwDivSubS.res, RegFile.get, E.eval, BinOp.eval, hu1_10, hvd_div]
          have hlo_even : (hiB' * 2 ^ (63 - rem) + 2 * q) = 2 * (hiB' * 2 ^ (63 - (rem + 1)) + q) := by rw [hpow_hi]; ring
          have hor : (BitVec.ofNat 64 (hiB' * 2 ^ (63 - rem) + 2 * q) ||| 1#64 : Word) = BitVec.ofNat 64 (hiB' * 2 ^ (63 - rem) + (2 * q + 1)) := by
            have := bv_or_shift_eq_add (a := 1) (b := hiB' * 2 ^ (63 - (rem + 1)) + q) (k := 1) (by decide) (by decide) (by omega)
            rw [show (1#64 : Word) = BitVec.ofNat 64 1 from rfl, BitVec.or_comm,
              show BitVec.ofNat 64 (hiB' * 2 ^ (63 - (rem + 1)) + q) <<< 1 = BitVec.ofNat 64 (hiB' * 2 ^ (63 - rem) + 2 * q) by
                apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, pow_one, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt hshl_lt]; omega] at this
            rw [this]; congr 1; omega
          exact hor
    obtain ⟨u2, k2, hk2, hst2, hu2pc, hu2_15, hu2_10, hu2_7, hu2_12, hr2, hm2⟩ := hreach
    have hstT := symRun_reloc uwDivTailS uwDivTaili (uw_sub hc hcb 34 2 uwDivTail (by decide) rfl rfl) u2 hu2pc
      (by simp [Result.obligs, uwDivTailS.res, Oblig.all])
    set u3 := uwDivTailS.res.st.toState u2 _ with hu3
    have hr3 := SymState.regsPreserved (clob := [.x7]) (st := uwDivTailS.res.st) rfl u2 (uwDivTailS.res.pc.eval u2 + ((b + BitVec.ofNat 64 (4 * 34)) - 0x1000#64))
    have hm3 := SymState.memEq_of_nil (st := uwDivTailS.res.st) rfl u2 (uwDivTailS.res.pc.eval u2 + ((b + BitVec.ofNat 64 (4 * 34)) - 0x1000#64))
    have hdec : BitVec.ofNat 64 (rem + 2) + 0xffffffffffffffff#64 = BitVec.ofNat 64 (rem + 1) := bv_add_neg_one (by omega)
    have hne0 : BitVec.ofNat 64 (rem + 1) ≠ 0#64 := by
      intro h; have := congrArg BitVec.toNat h; rw [bv_ofNat_toNat_of_lt (by omega)] at this; simp at this
    have hu3pc : u3.pc = b + BitVec.ofNat 64 (4 * 27) := by
      simp only [hu3, SymState.toState_pc, uwDivTailS.res, E.eval, BinOp.eval, CmpOp.eval, hu2_7, hdec, bne_iff_ne, if_pos hne0]
      exact bv_reloc_off b _ _ _ rfl
    have hq'_lt : 2 * q + v / d < 2 ^ (63 - rem) := by
      have : v / d ≤ 1 := Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by omega))
      rw [hpow_hi]; omega
    obtain ⟨t, kT, cycT, hkT, hcycT, hstRest, htpc, ht15, ht10, hrT, hmT⟩ :=
      ih (by omega) (v % d) (2 * q + v / d) hiB' u3 (Nat.mod_lt _ hd0) hq'_lt hhiB'_lt hu3pc
        ((hr3 .x15 (by decide)).trans hu2_15)
        (by simp only [hu3, SymState.toState_getReg, uwDivTailS.res, RegFile.get, E.eval, BinOp.eval, hu2_7, hdec])
        ((hr3 .x10 (by decide)).trans hu2_10)
        ((hr3 .x12 (by decide)).trans hu2_12)
    refine ⟨t, 5 + k2 + 2 + kT, 5 + k2 + 2 + cycT, by omega, by omega,
      ((hstPre.trans hst2).trans hstT).trans hstRest, htpc,
      by rw [ht15, hstep_math.1], by rw [ht10, hstep_math.2],
      (((hr1.trans hr2 (c := [.x7, .x10, .x15, .x28]) (by decide) (by decide)).trans hr3 (fun _ h => h) (by decide)).trans hrT (fun _ h => h) (fun _ h => h)),
      fun a => by rw [hmT, hm3, hm2, hm1]⟩

theorem uwDiv_run (hpc : s.pc = b + BitVec.ofNat 64 (4 * 26)) {V d : Nat}
    (hd0 : 0 < d) (hd63 : d < 2 ^ 63) (hhi : V / 2 ^ 64 < d)
    (h10 : s.getReg .x10 = BitVec.ofNat 64 V) (h15 : s.getReg .x15 = BitVec.ofNat 64 (V / 2 ^ 64))
    (h12 : s.getReg .x12 = BitVec.ofNat 64 d) :
    ∃ t k cyc, k ≤ 577 ∧ cyc ≤ 577 ∧ Steps image s k cyc t ∧
      t.pc = b + BitVec.ofNat 64 (4 * 36) ∧
      t.getReg .x10 = BitVec.ofNat 64 (V / d) ∧
      t.getReg .x15 = BitVec.ofNat 64 (V % d) ∧
      RegsPreserved [.x7, .x10, .x15, .x28] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have hstI := symRun_reloc uwDivInitS uwDivIniti (uw_sub hc hcb 26 1 uwDivInit (by decide) rfl rfl) s hpc
    (by simp [Result.obligs, uwDivInitS.res, Oblig.all])
  set u1 := uwDivInitS.res.st.toState s _ with hu1
  have hrI : RegsPreserved [.x7] s u1 := SymState.regsPreserved (st := uwDivInitS.res.st) rfl s (uwDivInitS.res.pc.eval s + ((b + BitVec.ofNat 64 (4 * 26)) - 0x1000#64))
  have hmI := SymState.memEq_of_nil (st := uwDivInitS.res.st) rfl s (uwDivInitS.res.pc.eval s + ((b + BitVec.ofNat 64 (4 * 26)) - 0x1000#64))
  have hu1pc : u1.pc = b + BitVec.ofNat 64 (4 * 27) := by
    simp only [hu1, SymState.toState_pc, uwDivInitS.res, E.eval]; exact bv_reloc_off b _ _ _ rfl
  have hV_eq : V / 2 ^ 64 * 2 ^ 64 + V % 2 ^ 64 = V := by omega
  have hu1_10 : u1.getReg .x10 = BitVec.ofNat 64 (V % 2 ^ 64 * 2 ^ (63 - 63) + 0) := by
    rw [hrI .x10 (by decide), h10]; apply BitVec.eq_of_toNat_eq; simp
  obtain ⟨t, kL, cL, hkL, hcL, hstL, htpc, ht15, ht10, hrL, hmL⟩ :=
    div_loop hc hcb d hd0 hd63 63 (by decide) (V / 2 ^ 64) 0 (V % 2 ^ 64) u1
      hhi (by decide) (Nat.mod_lt _ (by positivity)) hu1pc
      ((hrI .x15 (by decide)).trans h15)
      (by simp [hu1, uwDivInitS.res, RegFile.get, E.eval]) hu1_10
      ((hrI .x12 (by decide)).trans h12)
  refine ⟨t, 1 + kL, 1 + cL, by omega, by omega, hstI.trans hstL, htpc, ?_, ?_,
    hrI.trans hrL (by decide) (fun _ h => h), fun a => (hmL a).trans (hmI a)⟩
  · rw [ht10]; exact congrArg (BitVec.ofNat 64) (by rw [Nat.zero_mul, Nat.zero_add, show V / 2 ^ 64 * 2 ^ 64 + V % 2 ^ 64 = V by omega])
  · rw [ht15]; exact congrArg (BitVec.ofNat 64) (by rw [show V / 2 ^ 64 * 2 ^ 64 + V % 2 ^ 64 = V by omega])

theorem uwGV_run (hEq : code = CODE_unrank_wotsV) (hpc : s.pc = b + BitVec.ofNat 64 (4 * 36)) (hgp : s.getReg .x3 = 0x1000#64) : ∃ t, Steps image s 3 3 t ∧ t.pc = b + BitVec.ofNat 64 (4 * 39) ∧
    t.getReg .x11 = s.getReg .x16 ∧ t.getReg .x13 = BitVec.ofNat 64 0x1260 ∧ t.getReg .x14 = BitVec.ofNat 64 11 ∧
    RegsPreserved [.x11, .x13, .x14] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have hsub : CodeAt image (b + BitVec.ofNat 64 (4 * 36)) uwG := by
    subst hEq
    have h1 := CodeAt.sub hc 36 3 (by decide)
    rw [show (CODE_unrank_wotsV.drop 36).take 3 = uwG by decide +kernel] at h1
    exact h1
  have h := symRun_reloc uwGs uwGi hsub s hpc (by simp [Result.obligs, uwGs.res, Oblig.all])
  exact ⟨_, h, bv_reloc_off b _ _ _ (by simp [uwGs.res, E.eval]), rfl,
    by simp [SymState.toState_getReg, uwGs.res, RegFile.get, E.eval, BinOp.eval, hgp],
    rfl, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩

theorem uwHV_run (hEq : code = CODE_unrank_wotsV) (hpc : s.pc = b + BitVec.ofNat 64 (4 * 40)) : ∃ t, Steps image s 4 4 t ∧ t.pc = b + BitVec.ofNat 64 (4 * 44) ∧
    t.getReg .x10 = s.getReg .x15 ∧ t.getReg .x11 = s.getReg .x17 ∧ t.getReg .x14 = s.getReg .x30 ∧ t.getReg .x1 = s.getReg .x31 ∧
    RegsPreserved [.x1, .x10, .x11, .x14] s t ∧ ∀ a, t.getMem a = s.getMem a := by
  have hsub : CodeAt image (b + BitVec.ofNat 64 (4 * 40)) uwH := by
    subst hEq
    have h1 := CodeAt.sub hc 40 4 (by decide)
    rw [show (CODE_unrank_wotsV.drop 40).take 4 = uwH by decide +kernel] at h1
    exact h1
  have h := symRun_reloc uwHs uwHi hsub s hpc (by simp [Result.obligs, uwHs.res, Oblig.all])
  exact ⟨_, h, bv_reloc_off b _ _ _ (by simp [uwHs.res, E.eval]), rfl, rfl, rfl, rfl, SymState.regsPreserved rfl s _, SymState.memEq_of_nil rfl s _⟩
end


/-- The search for the sum of the left half. -/
theorem split_run {image : Image} {b : Word} {code : List (BitVec 32)} (hc : CodeAt image b code) (hcb : code = CODE_unrank_wotsV) {tbl w g V : Nat} (hw : w ≤ 54) (hg : g ≤ 11)
    (hV : V ≤ 445) (ht8 : tbl % 8 = 0) (htb : tbl ≤ 0x28000) : ∀ (fuel d r : Nat) (s : MachineState), s.pc = b + BitVec.ofNat 64 (4 * 14) →
    DpInMem s tbl w V → r < ∑ j ∈ Finset.range fuel, sc w g V (d + j) → r < 2 ^ 128 → d + fuel = V + 1 →
    s.getReg .x10 = BitVec.ofNat 64 r → s.getReg .x15 = BitVec.ofNat 64 (r / 2 ^ 64) →
    s.getReg .x16 = BitVec.ofNat 64 (ent tbl 11 d) → s.getReg .x17 = BitVec.ofNat 64 (ent tbl g (V - d)) →
    let x := find (sc w g V) fuel d r
    ∃ t k c, k ≤ 12 * (x.1 - d) + 7 ∧ c ≤ 18 * (x.1 - d) + 13 ∧ Steps image s k c t ∧
      t.pc = b + BitVec.ofNat 64 (4 * 26) ∧ t.getReg .x10 = BitVec.ofNat 64 x.2 ∧ t.getReg .x15 = BitVec.ofNat 64 (x.2 / 2 ^ 64) ∧
      t.getReg .x16 = BitVec.ofNat 64 (ent tbl 11 x.1) ∧ t.getReg .x17 = BitVec.ofNat 64 (ent tbl g (V - x.1)) ∧
      t.getReg .x12 = BitVec.ofNat 64 (cntW w g (V - x.1)) ∧
      RegsPreserved [.x5, .x7, .x16, .x17, .x10, .x15, .x12, .x28, .x29] s t ∧ ∀ a, t.getMem a = s.getMem a
  | 0, _, _, _, _, _, hr, _, _, _, _, _, _ => by simp at hr
  | fuel + 1, d, r, s, hpc, hdp, hr, hr128, hf, h10, h15, h8, h9 => by
    intro x
    have he : ent tbl 11 d + 16 < 2 ^ 24 ∧ ent tbl 11 d % 8 = 0 ∧ ent tbl g (V - d) + 16 < 2 ^ 24 ∧ ent tbl g (V - d) % 8 = 0 ∧ 8 ≤ ent tbl g (V - d) := by
      unfold ent; omega
    obtain ⟨t1, k1, c1, hk1, hc1, s1, p1, a7, a29, a12, r1, m1⟩ := cmp_run hc hcb s hpc (x := cntW w 11 d) (y := cntW w g (V - d)) hr128
      (cnt_lt64 hw (by omega) _) (cnt_lt64 hw hg _) (by rw [h8]; exact valid8 (by omega) (by unfold MEMORY_BYTES; omega))
      (by rw [h9]; exact valid8 (by omega) (by unfold MEMORY_BYTES; omega)) (by rw [h8]; exact hdp 11 (by omega) d (by omega))
      (by rw [h9]; exact hdp g hg (V - d) (by omega)) h10 h15
    change t1.pc = if r < sc w g V d then _ else _ at p1
    by_cases hlt : r < sc w g V d
    · have hx : x = (d, r) := by simp only [x]; rw [find, if_pos hlt]
      rw [if_pos hlt] at p1
      rw [hx]
      exact ⟨t1, k1, c1, by omega, by omega, s1, p1, (r1 _ (by decide)).trans h10, (r1 _ (by decide)).trans h15, (r1 _ (by decide)).trans h8,
        (r1 _ (by decide)).trans h9, a12, r1.mono (by decide), m1⟩
    · have hx : x = find (sc w g V) fuel (d + 1) (r - sc w g V d) := by simp only [x]; rw [find, if_neg hlt]
      rw [if_neg hlt] at p1
      have hr' := sum_shift hr hlt
      have hfu : fuel ≠ 0 := by rintro rfl; simp at hr'
      have hsp := find_spec _ _ _ _ hr'
      rw [← hx] at hsp
      obtain ⟨t2, s2, p2, b8, b9, b10, b15, r2, m2⟩ := uwD_run hc hcb t1 p1 (P := sc w g V d) (by omega) hr128 ((r1 _ (by decide)).trans h10)
        ((r1 _ (by decide)).trans h15) a7 a29
      rw [r1 .x16 (by decide), h8] at b8
      rw [r1 .x17 (by decide), h9, show (8#64 : Word) = BitVec.ofNat 64 8 from rfl, bv_ofNat_sub (by omega) (by omega)] at b9
      have H := split_run hc hcb hw hg hV ht8 htb fuel (d + 1) (r - sc w g V d) t2 p2 (fun i hi y hy => by rw [m2, m1]; exact hdp i hi y hy) hr' (by omega) (by omega)
        b10 b15 (b8.trans ((ofNat_add _ 8).trans (congrArg (BitVec.ofNat 64) (by unfold ent; omega))))
        (b9.trans (congrArg (BitVec.ofNat 64) (by unfold ent; omega)))
      rw [← hx] at H
      obtain ⟨t3, k3, c3, hk3, hc3, s3, p3, w10, w15, w8, w9, w12, r3, m3⟩ := H
      exact ⟨t3, _, _, by omega, by omega, (s1.trans s2).trans s3, p3, w10, w15, w8, w9, w12,
        (r1.trans r2 (c := [.x5, .x7, .x16, .x17, .x10, .x15, .x12, .x28, .x29]) (by decide) (by decide)).trans r3 (by decide) (by decide),
        fun a => by rw [m3, m2, m1]⟩

end V

end ShrincsGolfCandidate.S2769.Machine.WDp
