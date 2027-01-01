-- SPDX-License-Identifier: Apache-2.0
import ShrincsGolfCandidate.CamusA156.Signer.CloseSize

/-! The two runs have independent instruction fuel.  The second run must be given
    enough fuel for the first run's actual cycle count plus the current allowance. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
namespace A156.Shrink
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open A156.Sign
open A156.Yukon (log log_map log_query log_pure)
open ShrincsGolfCandidate.M167_2832.Machine.Rv (execute_ordinary execute_hash)

structure Observation where
  exit : Riscv.Exit
  mem : Word → Word
  time : Nat
  queries : A156.Paid.Log

def observe (a : Image) (h : Hash) (s : MachineState) (k : Nat) : Observation :=
  let p := execute a k s
  let r := evalWithAnswerFn h p
  ⟨r.exit, r.state.mem, r.cycles, log h p⟩

def Observation.add (x : Observation) (c : Nat) (qs : A156.Paid.Log := []) :=
  { x with time := c + x.time, queries := qs ++ x.queries }

structure Agrees (d : Nat) (x y : Observation) : Prop where
  status : y.exit = x.exit
  memory : y.exit = .success → y.mem = x.mem
  cost : y.time ≤ x.time + d
  queries : y.queries = x.queries

def Refines (a b : Image) (h : Hash) (k d : Nat) (s t : MachineState) : Prop :=
  ∀ f, f ≤ k → (observe a h s f).time < f →
  ∀ l, (observe a h s f).time + d < l → Agrees d (observe a h s f) (observe b h t l)

variable {a b : Image} {s t u v : MachineState} {h : Hash}
  {i j c d e k n : Nat} {op : Instr} {qs : A156.Paid.Log}

def Step (a : Image) (h : Hash) (s u : MachineState) (c : Nat) (qs : A156.Paid.Log := []) :=
  ∀ f, observe a h s (f+1) = (observe a h u f).add c qs

theorem stepOf (z : Here a i op) (p : s.pc = addr i)
    (o : ordinaryStep s (.base op) = some u) : Step a h s u (instructionCycles (.base op)) := by
  intro f
  simp only [observe, execute_ordinary f (z s p) o, evalWithAnswerFn_map, log_map,
    Observation.add, Execution.charge, List.nil_append]

theorem hashStep (z : Here a i .ECALL) (p : s.pc = addr i) (r : s.getReg .x5 = 0)
    (ok : hashArgumentsValid s = true) :
    Step a h s (writeHash s (h (hashInput s))) (130 * (hashInput s).blocks)
      [(hashInput s, h (hashInput s))] := by
  intro f
  unfold observe
  rw [execute_hash f (z s p) r ok]
  simp only [log_query, log_map, evalWithAnswerFn_bind, evalWithAnswerFn_map, Execution.charge,
    ORACLE_QUERY_RISCV_CYCLES, Observation.add, List.cons_append, List.nil_append]
  rfl

theorem fault (z : Here a i op) (p : s.pc = addr i) (ne : op ≠ .ECALL)
    (o : ordinaryStep s (.base op) = none) (f : Nat) :
    observe a h s (f+1) = ⟨.failure, s.mem, 1, []⟩ := by
  have eq : execute a (f+1) s = pure ⟨.failure, s, 1, 0⟩ := by
    have fetchOk := z s p
    cases op <;> first | exact absurd rfl ne | simp only [execute, fetchOk, o]
  simp only [observe, eq, evalWithAnswerFn_pure, log_pure]

theorem stopStep (z : Here a i .ECALL) (p : s.pc = addr i)
    (r : ¬ (s.getReg .x5 = 0 ∧ hashArgumentsValid s = true)) (f : Nat) :
    observe a h s (f+1) =
      ⟨if s.getReg .x5 = 1 ∧ s.getReg .x10 = 0 then .success else .failure, s.mem, 1, []⟩ := by
  by_cases v : s.getReg .x5 = 1
  · by_cases w : s.getReg .x10 = 0 <;>
      simp [observe, execute, z s p, v, w, log_pure, evalWithAnswerFn_pure]
  · simp only [observe, execute, z s p, Bool.and_eq_true, decide_eq_true_eq, if_neg r,
      v, false_and, ↓reduceIte, log_pure, evalWithAnswerFn_pure]

theorem Refines.zero : Refines a b h 0 d s t := by
  intro f le fuel
  omega

theorem Refines.mono (x : Refines a b h k d s t) (lk : n ≤ k) (ld : d ≤ e) :
    Refines a b h n e s t := by
  intro f lf fuel l enough
  have y := x f (by omega) fuel l (by omega)
  exact ⟨y.status, y.memory, y.cost.trans (by omega), y.queries⟩

theorem together (x : Step a h s u c qs) (y : Step b h t v c qs) (pos : 1 ≤ c)
    (tail : Refines a b h k d u v) : Refines a b h (k+1) d s t := by
  intro f hf fuel l enough
  cases f with
  | zero => omega
  | succ f =>
    cases l with
    | zero => omega
    | succ l =>
      rw [x] at fuel enough ⊢
      rw [y]
      simp only [Observation.add] at fuel enough
      have r := tail f (by omega) (by omega) l (by omega)
      refine ⟨r.status, r.memory, ?_, ?_⟩
      · simp only [Observation.add]
        have := r.cost
        omega
      · simp only [Observation.add, r.queries]

theorem original (x : Step a h s u 1) (tail : Refines a b h k (d+1) u t) :
    Refines a b h (k+1) d s t := by
  intro f hf fuel l enough
  cases f with
  | zero => omega
  | succ f =>
    rw [x] at fuel enough ⊢
    simp only [Observation.add] at fuel enough
    have r := tail f (by omega) (by omega) l (by omega)
    refine ⟨r.status, r.memory, ?_, r.queries⟩
    simp only [Observation.add]
    have := r.cost
    omega

theorem inserted (x : Step b h t v 1) (tail : Refines a b h k d s v) :
    Refines a b h k (d+1) s t := by
  intro f hf fuel l enough
  cases l with
  | zero => omega
  | succ l =>
    rw [x]
    have r := tail f hf fuel l (by omega)
    refine ⟨r.status, r.memory, ?_, r.queries⟩
    simp only [Observation.add]
    have := r.cost
    omega

theorem matchedEnd {x : Observation} (left : ∀ f, observe a h s (f+1) = x)
    (right : ∀ f, observe b h t (f+1) = x) : Refines a b h k d s t := by
  intro f hf fuel l enough
  cases f with
  | zero => omega
  | succ f =>
    cases l with
    | zero => omega
    | succ l =>
      rw [left, right]
      exact ⟨rfl, fun _ ↦ rfl, by omega, rfl⟩

/-- A fault or a denied charge can stop the original early without making a query. -/
def Fails (a : Image) (h : Hash) (s : MachineState) (minimum : Nat) :=
  ∀ f, (observe a h s f).time < f →
    (observe a h s f).exit = .failure ∧ (observe a h s f).queries = [] ∧
    minimum ≤ (observe a h s f).time

theorem Fails.before (x : Step a h s u 1) (y : Fails a h u n) : Fails a h s (n+1) := by
  intro f fuel
  cases f with
  | zero => omega
  | succ f =>
    rw [x] at fuel ⊢
    simp only [Observation.add, List.nil_append] at fuel ⊢
    obtain ⟨r, w, m⟩ := y f (by omega)
    exact ⟨r, w, by omega⟩

theorem Fails.beforeAny (x : Step a h s u c) (hc : 1 ≤ c) (y : Fails a h u 1) :
    Fails a h s 1 := by
  intro f fuel
  cases f with
  | zero => omega
  | succ f =>
    rw [x] at fuel ⊢
    simp only [Observation.add, List.nil_append] at fuel ⊢
    obtain ⟨r, w, _⟩ := y f (by omega)
    exact ⟨r, w, by omega⟩

theorem Fails.terminal (eq : ∀ f, observe a h s (f+1) = ⟨.failure, s.mem, 1, []⟩) :
    Fails a h s 1 := by
  intro f fuel
  cases f with
  | zero => omega
  | succ f => rw [eq]; exact ⟨rfl, rfl, le_rfl⟩

theorem Fails.weaken (x : Fails a h s n) (le : c ≤ n) : Fails a h s c :=
  fun f l ↦ ⟨(x f l).1, (x f l).2.1, le.trans (x f l).2.2⟩

theorem Fails.breakpoint (x : Fails a h s 1) (z : Here b j .EBREAK) (p : t.pc = addr j) :
    Refines a b h k d s t := by
  intro f _ fuel l enough
  obtain ⟨r, q, m⟩ := x f fuel
  cases l with
  | zero => omega
  | succ l =>
    rw [fault z p (by decide) rfl]
    exact ⟨r.symm, by simp, by dsimp; omega, q.symm⟩

end A156.Shrink
