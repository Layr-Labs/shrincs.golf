import ShrincsGolfCandidate.V3.RvCommon

namespace ShrincsGolfCandidate.V3.Compact2941.RetryMachine

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 Rv RvCommon

set_option maxRecDepth 22000
set_option linter.unusedSimpArgs false

inductive Site where | message | wots deriving DecidableEq

def retryPc : Site → Word | .message => 0x1f6c | .wots => 0x1f84
def bodyPc : Site → Word | .message => 0x1f70 | .wots => 0x1f88
def callPc : Site → Word | .message => 0x1130 | .wots => 0x1c14
def destination : Site → Word | .message => 0x2220 | .wots => 0x2200
def increment : Site → Word | .message => 256 | .wots => 16777216

private abbrev image := Images.verifyImage

shrincs_block msgGuard := symRunAux {} (Images.verifyCode.drop 987) 0x1f6c 1 SymState.init
shrincs_block wotsGuard := symRunAux {} (Images.verifyCode.drop 993) 0x1f84 1 SymState.init
shrincs_block msgBody := pathRun {} image 0x1130 16 0x1f70 hashBases
shrincs_block wotsBody := pathRun {} image 0x1c14 16 0x1f88 hashBases

shrincs_block badJump := pathRun {} image 0x1f60 2 0x2270 SymState.init

private def guard : Site → Result | .message => msgGuard.res | .wots => wotsGuard.res
private def body : Site → Result | .message => msgBody.res | .wots => wotsBody.res

def keepRegs : List Reg := [.x3, .x8, .x9, .x18, .x19, .x20, .x21, .x22, .x23, .x24, .x25, .x26, .x27, .x31]

structure Call (p : Site) (s : MachineState) (left : Nat) : Prop where
  pc : s.pc = callPc p
  retry : s.getReg .x1 = BitVec.ofNat 64 left
  selector : s.getReg .x5 = 0
  arg0 : s.getReg .x10 = 0x2000
  length : s.getReg .x11 = 64
  arg2 : s.getReg .x12 = destination p
  src : s.getReg .x31 = 0x2000
  dst : s.getReg .x3 = 0x2200

theorem call_fetch (p : Site) (s : MachineState) (hp : s.pc = callPc p) :
    fetch image s = some (.base .ECALL) := by
  unfold fetch
  rw [hp]
  cases p <;> rfl

theorem call_valid (p : Site) (s : MachineState) (n : Nat) (hc : Call p s n) :
    hashArgumentsValid s = true := by
  cases p with
  | message => exact hashArguments_digest s hc.arg0 hc.length hc.arg2
  | wots => exact hashArguments_fixed s hc.arg0 hc.length hc.arg2

private theorem guard_path (p : Site) (s : MachineState) (hp : s.pc = retryPc p) :
    Steps image s 1 1 ((guard p).toState s) := by
  cases p with
  | message => exact block_steps msgGuard (codeAt_drop image 0x1f6c 987 rfl (by decide)) trivial (init_entry s hp)
  | wots => exact block_steps wotsGuard (codeAt_drop image 0x1f84 993 rfl (by decide)) trivial (init_entry s hp)

private theorem guard_target (p : Site) (s : MachineState) (n : Nat) (hn : n < 16)
    (rem : s.getReg .x1 = BitVec.ofNat 64 n) :
    ((guard p).toState s).pc = (if n = 0 then 0x2270 else bodyPc p) := by
  have eq (z : Word) (q : Word) :
      (if s.getReg .x1 == 0 then z else q) = if n = 0 then z else q := by
    by_cases v : n = 0
    · subst n; simp [rem]
    · have h : BitVec.ofNat 64 n ≠ 0 := ofNat64_ne (by omega) (by decide) v
      rw [rem, if_neg v]; exact if_neg (by simpa only [beq_iff_eq] using h)
  cases p <;> exact eq _ _

private theorem guard_regs (p : Site) (s : MachineState) (r : Reg) :
    ((guard p).toState s).getReg r = s.getReg r := by cases p <;> cases r <;> rfl

private theorem guard_mem (p : Site) (s : MachineState) (a : Word) :
    ((guard p).toState s).getMem a = s.getMem a := by cases p <;> rfl

private theorem subOne (n : Nat) (hn : 0 < n) :
    BitVec.ofNat 64 n + (-1 : Word) = BitVec.ofNat 64 (n-1) := by
  cases n with
  | zero => omega
  | succ n =>
    change BitVec.ofNat 64 (n+1) + _ = BitVec.ofNat 64 n
    rw [← ofNat64_add, BitVec.add_assoc]
    exact BitVec.add_zero _

def WordFrame (s t : MachineState) : Prop := ∀ a : Word, a ≠ 0x2000 → t.getMem a = s.getMem a

theorem advance (p : Site) (s : MachineState) (n : Nat)
    (hp : s.pc = retryPc p) (hn : n < 16) (rem : s.getReg .x1 = BitVec.ofNat 64 n)
    (src : s.getReg .x31 = 0x2000) (dst : s.getReg .x3 = 0x2200) :
    ∃ k cy t, k ≤ 12 ∧ cy ≤ 12 ∧ Steps image s k cy t ∧ WordFrame s t ∧
      (∀ r ∈ keepRegs, t.getReg r = s.getReg r) ∧
      (if n = 0 then t.pc = 0x1f60 else Call p t (n-1) ∧ t.getMem 0x2000 = s.getMem 0x2000 + increment p) := by
  let g := (guard p).toState s
  have pre := guard_path p s hp
  have branch := guard_target p s n hn rem
  by_cases z : n = 0
  · have gpc : g.pc = 0x2270 := by simpa only [if_pos z] using branch
    let t := badJump.res.toState g
    have path : Steps image g 1 1 t := path_steps badJump trivial (init_entry g gpc)
    refine ⟨_, _, t, by decide, by decide, pre.trans path, ?_, ?_, ?_⟩
    · exact fun a _ => guard_mem p s a
    · intro r _; have same : t.getReg r=g.getReg r := by cases r <;> rfl
      exact same.trans (guard_regs p s r)
    · rw [if_pos z]
      rfl
  · have gpc : g.pc = bodyPc p := branch.trans (if_neg z)
    have gs : g.getReg .x31 = 0x2000 := (guard_regs ..).trans src
    have gd : g.getReg .x3 = 0x2200 := (guard_regs ..).trans dst
    let t := (body p).toState g
    have suffix : Steps image g (body p).steps (body p).cycles t := by
      cases p with
      | message => exact path_steps msgBody trivial (hashBases_entry g _ gpc gs gd)
      | wots => exact path_steps wotsBody trivial (hashBases_entry g _ gpc gs gd)
    have frame : WordFrame s t := by
      intro a ne
      have side : a.toNat < 0x2000 ∨ 0x2001 ≤ a.toNat := by
        by_contra! h
        apply ne
        apply BitVec.eq_of_toNat_eq
        change a.toNat = 8192
        omega
      refine (result_frame_outside_constants (body p) g 0x2000 0x2001 a side ?_).trans (guard_mem p s a)
      cases p <;> decide
    have regs (r : Reg) (hr : r ∈ keepRegs) : t.getReg r = s.getReg r := by
      simp only [keepRegs, List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst r
      all_goals cases p <;> first | exact src.symm | exact dst.symm | rfl
    refine ⟨_, _, t, ?_, ?_, pre.trans suffix, frame, regs, ?_⟩
    · cases p <;> decide
    · cases p <;> decide
    rw [if_neg z]
    constructor
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · cases p <;> rfl
      · have delta : g.getReg .x1 + (-1 : Word) = BitVec.ofNat 64 (n-1) := by
          rw [guard_regs, rem, subOne n (by omega)]
        cases p <;> exact delta
      all_goals cases p <;> rfl
    · cases p <;> rfl

end ShrincsGolfCandidate.V3.Compact2941.RetryMachine
