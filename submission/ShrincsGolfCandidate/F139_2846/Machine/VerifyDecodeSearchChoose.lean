import ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeSearchHead
import ShrincsGolfCandidate.F139_2846.Machine.CommonHelpers

namespace ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeSearchChoose

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Images
open ShrincsGolfCandidate.F139_2846.Machine.AutoLayout
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.CommonSub

set_option maxRecDepth 8000

private abbrev word := BitVec.ofNat 64

def chooseState (k : Fin 4) : SymState :=
  let regs := RegFile.init.set .x5 (.c (word (k.val + 1)))
  let regs := regs.set .x10 (.c (word k.val))
  let regs := regs.set .x12 (.c 1#64)
  let regs := regs.set .x13 (.c 2#64)
  { SymState.init with regs := regs.set .x14 (.c 3#64) }

shrincs_block choose1 := pathRun {} verifyImage 0x1798#64 30 0x174c#64 (chooseState 0)
shrincs_block choose2 := pathRun {} verifyImage 0x1798#64 30 0x174c#64 (chooseState 1)
shrincs_block choose3 := pathRun {} verifyImage 0x1798#64 30 0x174c#64 (chooseState 2)
shrincs_block choose4 := pathRun {} verifyImage 0x1798#64 30 0x174c#64 (chooseState 3)

private def chooseResult (k : Fin 4) : Result := [choose1.res, choose2.res, choose3.res, choose4.res][k.val]

private theorem chooseRun (k : Fin 4) :
    pathRun {} verifyImage 0x1798#64 30 0x174c#64 (chooseState k) = some (chooseResult k) := by
  fin_cases k
  exacts [choose1, choose2, choose3, choose4]

def falling (base initial : Reg) : Nat → E
  | 0 => .reg initial
  | j + 1 => .bin .mul (.bin .add (.reg base) (.c (-word (j + 1)))) (falling base initial j)

private theorem choose_expr (k : Fin 4) :
    (chooseResult k).st.regs.get .x31 =
      .bin .divu (falling .x20 .x30 k.val) (.c (word ((k.val + 1).factorial))) := by
  fin_cases k <;> rfl

private theorem mul_word (a b : Nat) : word a * word b = word (a * b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [word, BitVec.toNat_mul, BitVec.toNat_ofNat]
  exact (Nat.mul_mod a b _).symm

private theorem falling_eval (s : MachineState) (base initial : Reg) (n j : Nat) (hj : j ≤ n) (hn : n ≤ 269)
    (hBase : s.getReg base = word n) (hInit : s.getReg initial = word n) :
    (falling base initial j).eval s = word (n.descFactorial (j + 1)) := by
  induction j with
  | zero => simpa [falling, E.eval, Nat.descFactorial] using hInit
  | succ j ih =>
    simp only [falling, E.eval, BinOp.eval, hBase, ih (by omega)]
    rw [← BitVec.sub_eq_add_neg, bv_ofNat_sub (by omega) (by omega), mul_word, Nat.descFactorial]
    rfl

private theorem factorial_bound (n j : Nat) (hn : n ≤ 269) :
    n.descFactorial j ≤ 269 ^ j := by
  induction j with
  | zero => simp [Nat.descFactorial]
  | succ j ih =>
    rw [Nat.descFactorial, pow_succ]
    exact (Nat.mul_le_mul (by omega : n - j ≤ 269) ih).trans_eq (Nat.mul_comm _ _)

theorem eval_choose (s : MachineState) (base initial : Reg) (n : Nat) (k : Fin 4)
    (hn : n ≤ 269) (hk : k.val ≤ n) (hBase : s.getReg base = word n) (hInit : s.getReg initial = word n) :
    (E.bin .divu (falling base initial k.val) (.c (word ((k.val + 1).factorial)))).eval s =
      word (n.choose (k.val + 1)) := by
  have hbound := factorial_bound n (k.val + 1) hn
  have hb : n.descFactorial (k.val + 1) < 2 ^ 64 :=
    hbound.trans_lt (by fin_cases k <;> decide)
  simp only [E.eval, BinOp.eval, falling_eval s base initial n k.val hk hn hBase hInit]
  rw [rv64_divu_ofNat _ _ hb (by positivity) (by fin_cases k <;> decide),
    Nat.choose_eq_descFactorial_div_factorial]

abbrev clobbers : List Reg := [.x20, .x21, .x31]
private abbrev seedClobbers : List Reg := [.x5, .x10, .x12, .x13, .x14, .x20, .x21, .x31]

private def headCode := verify_block_1748.take 1
private theorem headCodeAt : CodeAt verifyImage 0x1748#64 headCode :=
  verify_codeAt_slice 466 1 (by rw [verifyCode_length]; decide)
shrincs_block halfBlock := symRun {} headCode 0x1748#64 2

/-- Evaluate the bounded falling product and exact division used in a
    simplex-search comparison. -/
theorem run (s : MachineState) (k : Fin 4) (n sum : Nat) (hn : n ≤ 269)
    (hkn : k.val + 1 ≤ n) (hsum : sum ≤ 538) (hnSum : sum / 2 = n)
    (hpc : s.pc = 0x1748#64) (h5 : s.getReg .x5 = word (k.val + 1))
    (h10 : s.getReg .x10 = word k.val) (h12 : s.getReg .x12 = 1#64)
    (h13 : s.getReg .x13 = 2#64) (h14 : s.getReg .x14 = 3#64)
    (h20 : s.getReg .x20 = word sum) (h30 : s.getReg .x30 = word n) :
    ∃ steps cycles t, steps ≤ cycles ∧ cycles ≤ 35 ∧ Steps verifyImage s steps cycles t ∧
      t.pc = 0x1798#64 ∧ t.getReg .x31 = word (n.choose (k.val + 1)) ∧ t.mem = s.mem ∧
      RegsPreserved clobbers s t := by
  let u := halfBlock.res.toState s
  have hsu := symRun_sound halfBlock headCodeAt s hpc (by simp [halfBlock.res, Result.obligs, Oblig.all])
  have hu20 : u.getReg .x20 = word n := by
    change BinOp.eval (.w .srl) (s.getReg .x20) 1#64 = _
    rw [h20, VerifyDecodeSearchHead.half_word sum hsum, hnSum]
  let r := chooseResult k
  let t := r.toState u
  have huStart : (chooseState k).toState u 0x174c#64 = u := by
    refine MachineState.ext' ?_ rfl rfl rfl rfl rfl rfl rfl
    funext rg
    cases rg <;> first
      | rfl
      | exact h5.symm
      | exact h10.symm
      | exact h12.symm
      | exact h13.symm
      | exact h14.symm
  have ho : ∀ o ∈ r.st.obl, o.holds u := by
    fin_cases k <;> simp [r, chooseResult, choose1.res, choose2.res, choose3.res, choose4.res]
  have hut := (pathRun_sound {} verifyImage 0x1798#64 u 30 0x174c#64
    (chooseState k) r (chooseRun k) ho).1
  rw [huStart] at hut
  have ht31 : t.getReg .x31 = word (n.choose (k.val + 1)) := by
    change (r.toState u).getReg .x31 = _
    rw [Result.toState_getReg, choose_expr]
    exact eval_choose u .x20 .x30 n k hn (by omega) hu20 h30
  have hb : r.steps ≤ r.cycles ∧ r.cycles ≤ 34 := by fin_cases k <;> decide
  refine ⟨1 + r.steps, 1 + r.cycles, t, by omega, by omega, hsu.trans hut, ?_, ht31, ?_, ?_⟩
  · dsimp only [t, r]
    fin_cases k <;> rfl
  · dsimp only [t, r]
    fin_cases k <;> rfl
  · have hru : RegsPreserved clobbers s u :=
      SymState.regsPreserved (st := halfBlock.res.st) rfl s _
    have hrt : RegsPreserved seedClobbers u t := by
      change RegsPreserved seedClobbers u ((chooseResult k).toState u)
      apply SymState.regsPreserved
      fin_cases k <;> rfl
    intro reg hreg
    by_cases hr : reg ∈ seedClobbers
    · have hfixed : reg = .x5 ∨ reg = .x10 ∨ reg = .x12 ∨ reg = .x13 ∨ reg = .x14 := by
        simp only [seedClobbers, clobbers, List.mem_cons, List.mem_singleton, not_or] at hr hreg
        tauto
      rcases hfixed with rfl | rfl | rfl | rfl | rfl <;>
        dsimp only [t, r] <;> fin_cases k <;>
        first | exact h5.symm | exact h10.symm | exact h12.symm | exact h13.symm | exact h14.symm
    · exact (hrt reg hr).trans (hru reg hreg)

end ShrincsGolfCandidate.F139_2846.Machine.VerifyDecodeSearchChoose
