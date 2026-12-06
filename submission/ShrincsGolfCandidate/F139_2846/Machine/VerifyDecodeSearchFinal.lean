import ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeSearchLoop

namespace ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeSearchFinal

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeSearchChoose (chooseState eval_choose falling)

set_option maxRecDepth 8000

private abbrev word := BitVec.ofNat 64
private def endPC (k : Fin 4) : Word := if k.val = 3 then 0x1838#64 else 0x180c#64

shrincs_block setupBlock := symRun {} verify_block_17a8 0x17a8#64 4
shrincs_block positive1 := pathRun {} verifyImage (endPC 0) 28 0x17c0#64 (chooseState 0)
shrincs_block positive2 := pathRun {} verifyImage (endPC 1) 28 0x17c0#64 (chooseState 1)
shrincs_block positive3 := pathRun {} verifyImage (endPC 2) 28 0x17c0#64 (chooseState 2)
shrincs_block positive4 := pathRun {} verifyImage (endPC 3) 28 0x17c0#64 (chooseState 3)
shrincs_block zero1 := pathRun {} verifyImage (endPC 0) 5 0x17b4#64 (chooseState 0)
shrincs_block zero2 := pathRun {} verifyImage (endPC 1) 5 0x17b4#64 (chooseState 1)
shrincs_block zero3 := pathRun {} verifyImage (endPC 2) 5 0x17b4#64 (chooseState 2)
shrincs_block zero4 := pathRun {} verifyImage (endPC 3) 5 0x17b4#64 (chooseState 3)

private def result (k : Fin 4) (large : Bool) : Result :=
  if large then [positive1.res, positive2.res, positive3.res, positive4.res][k.val]
  else [zero1.res, zero2.res, zero3.res, zero4.res][k.val]

private def entryPC (large : Bool) : Word := if large then 0x17c0#64 else 0x17b4#64

private theorem resultRun (k : Fin 4) (large : Bool) :
    pathRun {} verifyImage (endPC k) (if large then 28 else 5) (entryPC large) (chooseState k) =
      some (result k large) := by
  cases large <;> fin_cases k
  exacts [zero1, zero2, zero3, zero4, positive1, positive2, positive3, positive4]

abbrev clobbers : List Reg := [.x5, .x10, .x12, .x13, .x14, .x28, .x29, .x30]

/-- Recompute the binomial coefficient of the selected bar. The zero
    branch handles bars smaller than the order without unsigned underflow. -/
theorem run (s : MachineState) (k : Fin 4) (lo : Nat) (hl : lo ≤ 269)
    (hpc : s.pc = 0x17a8#64) (h7 : s.getReg .x7 = word lo)
    (h5 : s.getReg .x5 = word (k.val + 1)) (h10 : s.getReg .x10 = word k.val)
    (h12 : s.getReg .x12 = 1#64) (h13 : s.getReg .x13 = 2#64) (h14 : s.getReg .x14 = 3#64) :
    ∃ steps cycles t, steps ≤ cycles ∧ cycles ≤ 36 ∧ Steps verifyImage s steps cycles t ∧
      t.pc = (if k.val = 3 then 0x1838#64 else 0x180c#64) ∧
      t.getReg .x28 = word (lo.choose (k.val + 1)) ∧ t.mem = s.mem ∧
      RegsPreserved clobbers s t ∧ t.getReg .x5 = word (k.val + 1) ∧
      t.getReg .x10 = word k.val ∧ t.getReg .x12 = 1#64 ∧ t.getReg .x13 = 2#64 ∧ t.getReg .x14 = 3#64 := by
  let u := setupBlock.res.toState s
  have hsu := symRun_sound setupBlock codeAt_verify_block_17a8 s hpc
    (by simp [setupBlock.res, Result.obligs, Oblig.all])
  have hu28 : u.getReg .x28 = word lo := by
    change (s.getReg .x7 <<< (32 : Nat)) >>> (32 : Nat) = _
    rw [h7]
    apply BitVec.eq_of_toNat_eq
    simp only [word, BitVec.toNat_ushiftRight, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
      Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
    omega
  let large := decide (k.val + 1 ≤ lo)
  have huPc : u.pc = entryPC large := by
    change (if !(u.getReg .x28).ult (s.getReg .x5) then 0x17c0#64 else 0x17b4#64) = _
    rw [hu28, h5]
    have hc : (word lo).ult (word (k.val + 1)) = true ↔ lo < k.val + 1 := by
      rw [BitVec.ult_iff_toNat_lt, bv_ofNat_toNat_of_lt (by omega), bv_ofNat_toNat_of_lt (by omega)]
    by_cases h : k.val + 1 ≤ lo
    · rw [Bool.eq_false_iff.mpr (mt hc.mp (by omega))]
      simp [entryPC, large, h]
    · rw [hc.mpr (by omega)]
      simp [entryPC, large, h]
  let r := result k large
  let t := r.toState u
  have hStart : (chooseState k).toState u (entryPC large) = u := by
    refine MachineState.ext' ?_ rfl rfl huPc.symm rfl rfl rfl rfl
    funext rg
    cases rg <;> first
      | rfl
      | exact h5.symm
      | exact h10.symm
      | exact h12.symm
      | exact h13.symm
      | exact h14.symm
  have ho : ∀ o ∈ r.st.obl, o.holds u := by
    dsimp only [r]
    generalize large = b
    cases b <;> fin_cases k <;> simp [result, positive1.res, positive2.res, positive3.res, positive4.res,
      zero1.res, zero2.res, zero3.res, zero4.res]
  have hut := (pathRun_sound {} verifyImage (endPC k) u _ (entryPC large) (chooseState k)
    r (resultRun k large) ho).1
  rw [hStart] at hut
  have hbound : r.steps ≤ r.cycles ∧ r.cycles ≤ 33 := by
    dsimp only [r]
    generalize large = b
    cases b <;> fin_cases k <;> decide
  have h28 : t.getReg .x28 = word (lo.choose (k.val + 1)) := by
    by_cases h : k.val + 1 ≤ lo
    · have hExpr : (result k true).st.regs.get .x28 =
          .bin .divu (falling .x28 .x28 k.val) (.c (word ((k.val + 1).factorial))) := by
        fin_cases k <;> rfl
      simp only [t, r, large, h, decide_true, Result.toState_getReg, hExpr]
      exact eval_choose u .x28 .x28 lo k hl (by omega) hu28 hu28
    · rw [Nat.choose_eq_zero_of_lt (by omega : lo < k.val + 1)]
      simp only [t, r, large, h, decide_false, Result.toState_getReg]
      fin_cases k <;> rfl
  have htFacts : t.pc = endPC k ∧ t.mem = s.mem ∧
      RegsPreserved clobbers u t ∧ t.getReg .x5 = word (k.val + 1) ∧
      t.getReg .x10 = word k.val ∧ t.getReg .x12 = 1#64 ∧ t.getReg .x13 = 2#64 ∧ t.getReg .x14 = 3#64 := by
    dsimp only [t, r]
    generalize large = b
    cases b <;> fin_cases k <;>
      exact ⟨rfl, rfl, SymState.regsPreserved rfl u _, rfl, rfl, rfl, rfl, rfl⟩
  have hru : RegsPreserved clobbers s u := SymState.regsPreserved (st := setupBlock.res.st) rfl s _
  obtain ⟨htPc, htMem, htReg, ht5, ht10, ht12, ht13, ht14⟩ := htFacts
  exact ⟨3 + r.steps, 3 + r.cycles, t, by omega, by omega, hsu.trans hut, htPc, h28, htMem,
    hru.trans htReg (fun _ h => h) (fun _ h => h), ht5, ht10, ht12, ht13, ht14⟩

end ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeSearchFinal
