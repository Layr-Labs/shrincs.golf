import ShrincsGolfCandidate.F139_2846.Machine.VerifyAccRankWords

namespace ShrincsGolfCandidate.F139_2846.Machine.VerifyAccRankStep

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.VerifyAccRankWords

set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

abbrev dividend (s : MachineState) := pair s .x10 .x11
abbrev divisor (s : MachineState) := pair s .x14 .x13
abbrev clobbers : List Reg := [.x10, .x11, .x12, .x13, .x14, .x15, .x16, .x17]

shrincs_block initBlock := symRun {} verify_block_2478 0x2478#64 7
shrincs_block branchBlock := symRun {} verify_block_2490 0x2490#64 2
shrincs_block highBlock := symRun {} verify_block_2494 0x2494#64 3
shrincs_block lowBlock := symRun {} verify_block_249c 0x249c#64 2
shrincs_block bodyBlock := symRun {} verify_block_24a0 0x24a0#64 14

theorem init (s : MachineState) (hpc : s.pc = verify_pc_reduce_rank) :
    ∃ t, Steps verifyImage s 6 6 t ∧ t.pc = 0x2490#64 ∧
      dividend t = dividend s ∧ divisor t = pair s .x12 .x13 <<< 16 ∧
      t.getReg .x12 = 17#64 ∧ t.mem = s.mem ∧ RegsPreserved clobbers s t := by
  let t := initBlock.res.toState s
  have ho : initBlock.res.obligs s := by simp [initBlock.res, Result.obligs, Oblig.all]
  refine ⟨t, symRun_sound initBlock codeAt_verify_block_2478 s hpc ho,
    rfl, rfl, ?_, rfl, rfl, SymState.regsPreserved (st := initBlock.res.st) rfl s _⟩
  exact shift_left _ _

private theorem cmp (s : MachineState) (hpc : s.pc = 0x2490#64) :
    ∃ k ≤ 3, ∃ t, Steps verifyImage s k k t ∧ t.pc = 0x24a0#64 ∧
      t.getReg .x15 = (if (dividend s).ult (divisor s) then 1#64 else 0#64) ∧
      RegsPreserved [.x15] s t ∧ t.mem = s.mem := by
  let u := branchBlock.res.toState s
  have ho : branchBlock.res.obligs s := by simp [branchBlock.res, Result.obligs, Oblig.all]
  have hsu := symRun_sound branchBlock codeAt_verify_block_2490 s hpc ho
  have hsame (r : Reg) : u.getReg r = s.getReg r :=
    SymState.regsPreserved (st := branchBlock.res.st) (clob := []) rfl s _ r (by simp)
  have hp : u.pc = (if s.getReg .x11 = s.getReg .x13 then 0x249c#64 else 0x2494#64) := by
    simp [u, branchBlock.res, E.eval, CmpOp.eval, beq_iff_eq]
  have hm : u.mem = s.mem := rfl
  change ∃ _, _ ∧ ∃ _, _
  by_cases he : s.getReg .x11 = s.getReg .x13
  · rw [if_pos he] at hp
    let t := lowBlock.res.toState u
    have hut := symRun_sound lowBlock codeAt_verify_block_249c u hp
      (by simp [lowBlock.res, Result.obligs, Oblig.all])
    refine ⟨2, by decide, t, hsu.trans hut, rfl, ?_, ?_, hm⟩
    · change (if (u.getReg .x10).ult (u.getReg .x14) then 1#64 else 0#64) = _
      rw [hsame, hsame, dividend, divisor, pair, pair, ← less_eq, less, if_pos he]
    · intro r hr
      exact (SymState.regsPreserved (st := lowBlock.res.st) rfl u _ r hr).trans (hsame r)
  · rw [if_neg he] at hp
    let t := highBlock.res.toState u
    have hut := symRun_sound highBlock codeAt_verify_block_2494 u hp
      (by simp [highBlock.res, Result.obligs, Oblig.all])
    refine ⟨3, le_rfl, t, hsu.trans hut, rfl, ?_, ?_, hm⟩
    · change (if (u.getReg .x11).ult (u.getReg .x13) then 1#64 else 0#64) = _
      rw [hsame, hsame, dividend, divisor, pair, pair, ← less_eq, less, if_neg he]
    · intro r hr
      exact (SymState.regsPreserved (st := highBlock.res.st) rfl u _ r hr).trans (hsame r)

private theorem decrement (n : Nat) (hn : n < 17) :
    BinOp.eval (.w .add) (BitVec.ofNat 64 (n + 1)) (-1#64) = BitVec.ofNat 64 n := by
  interval_cases n <;> decide

private theorem counter_zero (n : Nat) (hn : n < 17) :
    (BitVec.ofNat 64 n = 0#64) ↔ n = 0 := by
  interval_cases n <;> decide

/-- One high-to-low quotient-bit iteration, with the unequal-high branch charged at its full length. -/
theorem step (s : MachineState) (n : Nat) (hn : n < 17) (hpc : s.pc = 0x2490#64)
    (hc : s.getReg .x12 = BitVec.ofNat 64 (n + 1)) :
    ∃ k ≤ 16, ∃ t, Steps verifyImage s k k t ∧
      t.pc = (if n = 0 then 0x24d4#64 else 0x2490#64) ∧
      dividend t = reduceOnce (dividend s) (divisor s) ∧ divisor t = divisor s >>> 1 ∧
      t.getReg .x12 = BitVec.ofNat 64 n ∧ t.mem = s.mem ∧ RegsPreserved clobbers s t := by
  obtain ⟨k, hk, u, hsu, huPc, huCmp, huRegs, huMem⟩ := cmp s hpc
  let t := bodyBlock.res.toState u
  have ho : bodyBlock.res.obligs u := by simp [bodyBlock.res, Result.obligs, Oblig.all]
  have hut := symRun_sound bodyBlock codeAt_verify_block_24a0 u huPc ho
  have htCnt : t.getReg .x12 = BitVec.ofNat 64 n := by
    change BinOp.eval (.w .add) (u.getReg .x12) (-1#64) = _
    rw [huRegs .x12 (by decide), hc, decrement n hn]
  have htPc : t.pc = (if n = 0 then 0x24d4#64 else 0x2490#64) := by
    change (if !(t.getReg .x12 == 0#64) then 0x2490#64 else 0x24d4#64) = _
    rw [htCnt]
    have hb : ((BitVec.ofNat 64 n) == 0#64) = decide (n = 0) := by
      apply Bool.eq_iff_iff.mpr
      rw [beq_iff_eq, counter_zero n hn, decide_eq_true_eq]
    rw [hb]
    by_cases h : n = 0 <;> simp [h]
  have hsame (r : Reg) (hr : r ≠ .x15) : u.getReg r = s.getReg r := huRegs r (by simpa using hr)
  have htSub : dividend t = reduceOnce (dividend s) (divisor s) := by
    have h10 := hsame .x10 (by decide)
    have h11 := hsame .x11 (by decide)
    have h13 := hsame .x13 (by decide)
    have h14 := hsame .x14 (by decide)
    change
      ((u.getReg .x11 - ((u.getReg .x15 + 0xffffffffffffffff#64) &&& u.getReg .x13) -
        (if (u.getReg .x10).ult ((u.getReg .x15 + 0xffffffffffffffff#64) &&& u.getReg .x14) then 1#64 else 0#64)) ++
        (u.getReg .x10 - ((u.getReg .x15 + 0xffffffffffffffff#64) &&& u.getReg .x14))) =
      reduceOnce (dividend s) (divisor s)
    rw [show (0xffffffffffffffff#64 : Word) = -1#64 by rfl, ← BitVec.sub_eq_add_neg,
      h10, h11, h13, h14, huCmp, dividend, divisor, pair, pair, ← less_eq]
    exact masked_sub _ _ _ _
  have htDiv : divisor t = divisor s >>> 1 := by
    have huDiv : divisor u = divisor s := by
      unfold divisor pair
      rw [hsame .x14 (by decide), hsame .x13 (by decide)]
    rw [← huDiv]
    exact shift_right _ _
  refine ⟨k + 13, by omega, t, hsu.trans hut, htPc, htSub, htDiv, htCnt, huMem, ?_⟩
  exact huRegs.trans (SymState.regsPreserved (st := bodyBlock.res.st) rfl u _) (fun r hr => by
    simp only [List.mem_singleton] at hr
    subst r
    decide) (fun _ hr => hr)

end ShrincsGolfCandidate.F139_2846.Machine.VerifyAccRankStep
