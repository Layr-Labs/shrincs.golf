import ShrincsGolfCandidate.ShrincsSignWotsRecoveryChainStep

/-! Repeat exactly the selected number of public WOTS recovery-chain hashes. -/
namespace ShrincsGolfCandidate.ShrincsSignWotsRecoveryChainLoop
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 ShrincsRv
open ShrincsSignWotsRecoveryChainStep
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 16384
set_option maxHeartbeats 300000

def answer (hash : Hash) (s : MachineState) : BitVec 256 := hash (query s)
def nextState (hash : Hash) (s : MachineState) : MachineState := next s (answer hash s)
def run (hash : Hash) : Nat → MachineState → MachineState
  | 0, s => s
  | n+1, s => run hash n (nextState hash s)

structure Invariant (i d : Nat) (s : MachineState) : Prop where
  stack : s.getReg .x2 = 16776128
  counter : s.getReg .x25 = BitVec.ofNat 64 i
  limit : s.getReg .x27 = BitVec.ofNat 64 d

theorem next_invariant (hash : Hash) (s : MachineState) (i : Fin 15) (d : Nat)
    (hs : Invariant i.val d s) : Invariant (i.val+1) d (nextState hash s) :=
  ⟨next_stack s _, next_counter s _ i hs.counter, (next_limit s _).trans hs.limit⟩

theorem invariant (hash : Hash) (s : MachineState) (n i d : Nat)
    (h : i+n ≤ d) (hd : d ≤ 15) (hs : Invariant i d s) :
    Invariant (i+n) d (run hash n s) := by
  induction n generalizing s i with
  | zero => simpa only [run, Nat.add_zero] using hs
  | succ n ih =>
    have hi : i < 15 := by omega
    have hn := next_invariant hash s ⟨i, hi⟩ d hs
    have hr := ih (nextState hash s) (i+1) (by omega) hn
    simpa only [run, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hr

theorem pc (hash : Hash) (s : MachineState) (n i : Nat) (d : Fin 16)
    (hn : 0 < n) (h : i+n ≤ d.val) (hs : Invariant i d.val s) :
    (run hash n s).pc = if i+n = d.val then 7200 else 7136 := by
  induction n generalizing s i with
  | zero => omega
  | succ n ih =>
    have hi : i < 15 := by have := d.isLt; omega
    by_cases hz : n = 0
    · subst n
      simpa only [run, nextState, ShrincsSignWotsRecoveryChainStep.nextPc, Nat.add_zero] using
        next_pc s (answer hash s) ⟨i, hi⟩ d hs.counter hs.limit
    · have hr := ih (nextState hash s) (i+1) (by omega) (by omega)
        (next_invariant hash s ⟨i, hi⟩ d.val hs)
      simpa only [run, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hr

theorem execute_loop (hash : Hash) (s : MachineState) (n i : Nat) (d : Fin 16)
    (h : i+n ≤ d.val) (hs : Invariant i d.val s) (hp : s.pc = 7136) (fuel : Nat) :
    evalWithAnswerFn hash (execute ShrincsMachine.signImage (fuel+807*n) s) =
      (evalWithAnswerFn hash (execute ShrincsMachine.signImage fuel (run hash n s))).charge
        (1106*n) n := by
  induction n generalizing s i with
  | zero => simp only [run, Nat.mul_zero, Nat.add_zero, charge_zero]
  | succ n ih =>
    have hi : i < 15 := by have := d.isLt; omega
    rw [show fuel+807*(n+1) = (fuel+807*n)+807 by omega,
      execute_step s hp hs.stack]
    simp only [evalWithAnswerFn_bind, evalWithAnswerFn_map]
    change (evalWithAnswerFn hash (execute ShrincsMachine.signImage (fuel+807*n)
      (nextState hash s))).charge 1106 1 = _
    by_cases hz : n = 0
    · subst n
      simp only [run, Nat.mul_zero, Nat.add_zero, Nat.zero_add, Nat.mul_one]
    · have hp' : (nextState hash s).pc = 7136 := by
        rw [nextState, next_pc s _ ⟨i, hi⟩ d hs.counter hs.limit]
        change (if i+1 = d.val then 7200#64 else 7136#64) = 7136
        exact if_neg (by omega)
      rw [ih (nextState hash s) (i+1) (by omega)
        (next_invariant hash s ⟨i, hi⟩ d.val hs) hp', charge_charge]
      simp only [run, Nat.mul_succ, Nat.add_comm]

end ShrincsGolfCandidate.ShrincsSignWotsRecoveryChainLoop
#print axioms ShrincsGolfCandidate.ShrincsSignWotsRecoveryChainLoop.execute_loop
