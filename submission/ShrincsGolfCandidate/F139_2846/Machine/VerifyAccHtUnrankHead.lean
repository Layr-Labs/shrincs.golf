import ShrincsGolfCandidate.F139_2846.Machine.VerifyAccHtUnrankCompare
import ShrincsGolfCandidate.F139_2846.Machine.VerifyAccHtUnrank
import ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeSearchHead

namespace ShrincsGolfCandidate.F139_2846.Machine.VerifyAccHtUnrankHead

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.Digits
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.VerifyAccHtUnrank (lower upper)
open ShrincsGolfCandidate.F139_2846.Machine.VerifyAccHtUnrankInit (word)
open private add_word w_extend from ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeSearchHead

set_option maxRecDepth 16000
set_option linter.unusedSimpArgs false

private theorem toNat32 (a : Nat) (ha : a < 2 ^ 32) : ((word a).truncate 32).toNat = a := by
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

theorem sub_word (a b : Nat) (hb : b ≤ a) (ha : a < 2 ^ 31) :
    BinOp.eval (.w .sub) (word a) (word b) = word (a - b) := by
  change (((word a).truncate 32 - (word b).truncate 32).signExtend 64) = _
  have hx : (word a).truncate 32 - (word b).truncate 32 = BitVec.ofNat 32 (a - b) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, toNat32 a (by omega), toNat32 b (by omega), BitVec.toNat_ofNat]
    omega
  rw [hx, w_extend _ (by omega)]

theorem ult_word (a b : Nat) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (word a).ult (word b) = decide (a < b) := by
  apply Bool.eq_iff_iff.mpr
  rw [BitVec.ult_iff_toNat_lt, bv_ofNat_toNat_of_lt ha, bv_ofNat_toNat_of_lt hb, decide_eq_true_eq]

private theorem lower_reg (s m : Nat) (hs : s ≤ 506) (hm : m ≤ 1518) :
    let a := BinOp.eval (.w .sub) (word s) (word m)
    ((if (word s).ult a then 1#64 else 0#64) + 0xffffffffffffffff#64) &&& a = word (s - m) := by
  dsimp only
  by_cases h : m ≤ s
  · rw [sub_word _ _ h (by omega), ult_word _ _ (by omega) (by omega)]
    simp only [show ¬s < s - m by omega, decide_false, Bool.false_eq_true, if_false]
    rw [show 0#64 + 0xffffffffffffffff#64 = BitVec.allOnes 64 from rfl, BitVec.allOnes_and]
  · let a := (word s).truncate 32 - (word m).truncate 32
    have han : a.toNat = 2 ^ 32 + s - m := by
      simp only [a, BitVec.toNat_sub, toNat32 s (by omega), toNat32 m (by omega)]
      omega
    have hmsb : a.msb = true := by
      rw [BitVec.msb_eq_decide, han]
      exact decide_eq_true (by omega)
    have hlarge : (word s).ult (a.signExtend 64) = true := by
      rw [BitVec.ult_iff_toNat_lt, bv_ofNat_toNat_of_lt (by omega),
        BitVec.toNat_signExtend, hmsb]
      simp only [if_true, han]
      omega
    change ((if (word s).ult (a.signExtend 64) then 1#64 else 0#64) +
      0xffffffffffffffff#64) &&& a.signExtend 64 = _
    rw [hlarge, show s - m = 0 by omega]
    simp

private def upperCode := (verifyCode.drop 1238).take 2
private theorem upperAt : CodeAt verifyImage 0x2358#64 upperCode :=
  verify_codeAt_slice 1238 2 (by rw [verifyCode_length]; decide)

shrincs_block upperBlock := symRun {} upperCode 0x2358#64 3
shrincs_block upperAlt := symRun {} verify_block_2360 0x2360#64 2
shrincs_block baseCall := symRun {} verify_block_2364 0x2364#64 13
shrincs_block beginSearch := symRun {} verify_block_2394 0x2394#64 5
shrincs_block searchHead := symRun {} verify_block_23a4 0x23a4#64 3
shrincs_block midCalc := symRun {} verify_block_23ac 0x23ac#64 9
shrincs_block useHigh := symRun {} verify_block_23e8 0x23e8#64 3
shrincs_block useLow := symRun {} verify_block_23fc 0x23fc#64 5

/-- Establish the search's upper bound from the remaining sum and alphabet. -/
theorem init_upper (s : MachineState) (w sum : Nat) (hw : w ≤ 70) (hs : sum ≤ 506)
    (hpc : s.pc = 0x2358#64) (h20 : s.getReg .x20 = word w) (h24 : s.getReg .x24 = word sum) :
    ∃ n ≤ 3, ∃ t, Steps verifyImage s n n t ∧ t.pc = 0x2364#64 ∧
      t.getReg .x27 = word (upper w sum) ∧ t.mem = s.mem ∧ RegsPreserved [.x27] s t := by
  let u := upperBlock.res.toState s
  have hsu := symRun_sound upperBlock upperAt s hpc (by simp [upperBlock.res, Result.obligs, Oblig.all])
  have hu27 : u.getReg .x27 = word (sum + 1) := by
    change BinOp.eval (.w .add) (s.getReg .x24) 1#64 = _
    rw [h24]
    exact add_word sum 1 (by omega)
  have hc : u.pc = if sum + 1 < w then 0x2364#64 else 0x2360#64 := by
    change (if (u.getReg .x27).ult (s.getReg .x20) then 0x2364#64 else 0x2360#64) = _
    rw [hu27, h20, ult_word _ _ (by omega) (by omega)]
    simp only [decide_eq_true_eq]
  have hur : RegsPreserved [.x27] s u := SymState.regsPreserved (st := upperBlock.res.st) rfl s _
  by_cases h : sum + 1 < w
  · exact ⟨2, by decide, u, hsu, hc.trans (if_pos h),
      by rwa [upper, Nat.min_eq_right (by omega)], rfl, hur⟩
  · let t := upperAlt.res.toState u
    have hut := symRun_sound upperAlt codeAt_verify_block_2360 u (hc.trans (if_neg h)) (by simp [upperAlt.res, Result.obligs, Oblig.all])
    refine ⟨3, le_rfl, t, hsu.trans hut, rfl, ?_, rfl, hur.trans
      (SymState.regsPreserved (st := upperAlt.res.st) rfl u _) (fun _ x => x) (fun _ x => x)⟩
    change u.getReg .x20 = word (upper w sum)
    rw [hur .x20 (by decide), h20, upper, Nat.min_eq_left (by omega)]

/-- Compute the first feasible digit and call the CDF on the base bound. -/
theorem call_base (s : MachineState) (l : Fin 4) (k sum : Nat)
    (hk : k < htL l) (hs : sum ≤ htTargetSum l) (hpc : s.pc = 0x2364#64)
    (h8 : s.getReg .x8 = word l.val) (h20 : s.getReg .x20 = word (htW l))
    (h21 : s.getReg .x21 = word k) (h24 : s.getReg .x24 = word sum) :
    ∃ t, Steps verifyImage s 12 15 t ∧ t.pc = 0x2aa0#64 ∧ t.getReg .x1 = 0x2394#64 ∧
      t.getReg .x10 = word l.val ∧ t.getReg .x11 = word (htW l) ∧ t.getReg .x12 = word k ∧
      t.getReg .x13 = word (sum - lower (htW l) k sum) ∧ t.getReg .x18 = word (lower (htW l) k sum) ∧
      t.mem = s.mem ∧ RegsPreserved [.x1, .x10, .x11, .x12, .x13, .x18] s t := by
  let t := baseCall.res.toState s
  have hst := symRun_sound baseCall codeAt_verify_block_2364 s hpc (by simp [baseCall.res, Result.obligs, Oblig.all])
  have hm : k * (htW l - 1) ≤ 1518 := by
    exact Nat.mul_le_mul (show k ≤ 22 by have := htL_le_23 l; omega) (show htW l - 1 ≤ 69 by fin_cases l <;> decide)
  have hs' := hs.trans (show htTargetSum l ≤ 506 by fin_cases l <;> decide)
  have h18 : t.getReg .x18 = word (lower (htW l) k sum) := by
    let m := s.getReg .x21 * (s.getReg .x20 + 0xffffffffffffffff#64)
    let b := BinOp.eval (.w .sub) (s.getReg .x24) m
    change ((if (s.getReg .x24).ult b then 1#64 else 0#64) + 0xffffffffffffffff#64) &&& b = _
    have hdec : s.getReg .x20 + 0xffffffffffffffff#64 = word (htW l - 1) := by
      rw [h20]
      fin_cases l <;> decide
    have hmul : m = word (k * (htW l - 1)) := by
      dsimp only [m]
      rw [h21, hdec]
      apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_mul, BitVec.toNat_ofNat, Nat.mod_mul_mod, Nat.mul_mod_mod]
    dsimp only [b]
    simp only [h24, hmul]
    exact lower_reg _ _ hs' hm
  refine ⟨t, hst, rfl, rfl, h8, h20, h21, ?_, h18, rfl,
    SymState.regsPreserved (st := baseCall.res.st) rfl s _⟩
  change BinOp.eval (.w .sub) (s.getReg .x24) (t.getReg .x18) = _
  rw [h24, h18]
  exact sub_word _ _ (Nat.sub_le ..) (by omega)

theorem start_search (s : MachineState) (hpc : s.pc = 0x2394#64) :
    ∃ t, Steps verifyImage s 4 4 t ∧ t.pc = 0x23a4#64 ∧
      t.getReg .x22 = s.getReg .x10 ∧ t.getReg .x23 = s.getReg .x11 ∧
      t.getReg .x25 = 0#64 ∧ t.getReg .x9 = 0#64 ∧ t.mem = s.mem ∧
      RegsPreserved [.x22, .x23, .x25, .x9] s t := by
  let t := beginSearch.res.toState s
  exact ⟨t, symRun_sound beginSearch codeAt_verify_block_2394 s hpc (by simp [beginSearch.res, Result.obligs, Oblig.all]),
    rfl, rfl, rfl, rfl, rfl, rfl, SymState.regsPreserved (st := beginSearch.res.st) rfl s _⟩

theorem search_head (s : MachineState) (lo hi : Nat) (hlt : lo < hi) (hhi : hi ≤ 70)
    (hpc : s.pc = 0x23a4#64) (h18 : s.getReg .x18 = word lo) (h27 : s.getReg .x27 = word hi) :
    ∃ t, Steps verifyImage s 2 2 t ∧ t.pc = (if lo + 1 < hi then 0x23ac#64 else 0x240c#64) ∧
      t.mem = s.mem ∧ RegsPreserved [.x10] s t := by
  let t := searchHead.res.toState s
  have ht := symRun_sound searchHead codeAt_verify_block_23a4 s hpc (by simp [searchHead.res, Result.obligs, Oblig.all])
  have h10 : t.getReg .x10 = word (lo + 1) := by
    change BinOp.eval (.w .add) (s.getReg .x18) 1#64 = _
    rw [h18]
    exact add_word lo 1 (by omega)
  refine ⟨t, ht, ?_, rfl, SymState.regsPreserved (st := searchHead.res.st) rfl s _⟩
  change (if !(t.getReg .x10).ult (s.getReg .x27) then 0x240c#64 else 0x23ac#64) = _
  rw [h10, h27, ult_word _ _ (by omega) (by omega)]
  by_cases h : lo + 1 < hi <;> simp [h]

theorem call_mid (s : MachineState) (l : Fin 4) (k sum lo hi : Nat)
    (hh : lo + 1 < hi) (hw : hi ≤ 70) (hm : (lo + hi) / 2 ≤ sum) (hs : sum ≤ 506)
    (hpc : s.pc = 0x23ac#64) (h8 : s.getReg .x8 = word l.val) (h18 : s.getReg .x18 = word lo)
    (h20 : s.getReg .x20 = word (htW l)) (h21 : s.getReg .x21 = word k)
    (h24 : s.getReg .x24 = word sum) (h27 : s.getReg .x27 = word hi) :
    ∃ t, Steps verifyImage s 8 8 t ∧ t.pc = 0x2aa0#64 ∧ t.getReg .x1 = 0x23cc#64 ∧
      t.getReg .x10 = word l.val ∧ t.getReg .x11 = word (htW l) ∧ t.getReg .x12 = word k ∧
      t.getReg .x13 = word (sum - (lo + hi) / 2) ∧ t.getReg .x26 = word ((lo + hi) / 2) ∧
      t.mem = s.mem ∧ RegsPreserved [.x1, .x10, .x11, .x12, .x13, .x26] s t := by
  let t := midCalc.res.toState s
  have ht := symRun_sound midCalc codeAt_verify_block_23ac s hpc (by simp [midCalc.res, Result.obligs, Oblig.all])
  have hmid : t.getReg .x26 = word ((lo + hi) / 2) := by
    change BinOp.eval (.w .srl) (s.getReg .x27 + s.getReg .x18) 1#64 = _
    rw [h27, h18, bv_ofNat_add, Nat.add_comm]
    exact VerifyDecodeSearchHead.half_word _ (by omega)
  refine ⟨t, ht, rfl, rfl, h8, h20, h21, ?_, hmid, rfl,
    SymState.regsPreserved (st := midCalc.res.st) rfl s _⟩
  change BinOp.eval (.w .sub) (s.getReg .x24) (t.getReg .x26) = _
  rw [h24, hmid]
  exact sub_word _ _ hm (by omega)

theorem shrink_high (s : MachineState) (hpc : s.pc = 0x23e8#64) :
    ∃ t, Steps verifyImage s 2 2 t ∧ t.pc = 0x23a4#64 ∧
      t.getReg .x27 = s.getReg .x26 ∧ t.mem = s.mem ∧ RegsPreserved [.x27] s t := by
  let t := useHigh.res.toState s
  exact ⟨t, symRun_sound useHigh codeAt_verify_block_23e8 s hpc (by simp [useHigh.res, Result.obligs, Oblig.all]),
    rfl, rfl, rfl, SymState.regsPreserved (st := useHigh.res.st) rfl s _⟩

theorem shrink_low (s : MachineState) (hpc : s.pc = 0x23fc#64) :
    ∃ t, Steps verifyImage s 4 4 t ∧ t.pc = 0x23a4#64 ∧
      t.getReg .x18 = s.getReg .x26 ∧ t.getReg .x25 = s.getReg .x10 ∧ t.getReg .x9 = s.getReg .x11 ∧
      t.mem = s.mem ∧ RegsPreserved [.x18, .x25, .x9] s t := by
  let t := useLow.res.toState s
  exact ⟨t, symRun_sound useLow codeAt_verify_block_23fc s hpc (by simp [useLow.res, Result.obligs, Oblig.all]),
    rfl, rfl, rfl, rfl, rfl, SymState.regsPreserved (st := useLow.res.st) rfl s _⟩

end ShrincsGolfCandidate.F139_2846.Machine.VerifyAccHtUnrankHead
