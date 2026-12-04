/-
Rv.Loop (INFRA). Loops of the images under a fixed hash function.

* `Reaches.loop` — the while rule. The invariant `P t k c qs` is about the state at the loop head AND
  the steps, cycles and trace accumulated since the loop was entered, so summed costs and the trace of
  the iterations are part of the invariant (e.g. "`c = 3 + 145 i` and `qs = stepInputs … i` where
  `i = n - a3`"). `Done` is any predicate of the head state (a counter reaching its bound, or a
  data-dependent exit such as a search accepting its candidate); `μ` is a variant that every iteration
  that is not the exit decreases. The rule stops AT the head of the exiting iteration: the exit test
  itself is the first block after the loop.
* `Reaches.iterate` — a loop whose head states are known as a sequence: exact sums of costs, the
  concatenated traces.
-/
import ShrincsGolfCandidate.BigRung.Rv.Fixed
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace ShrincsGolfCandidate.BigRung.Rv

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec

namespace Reaches

variable {H : Hash} {image : Image}

/-- **While rule** with invariant, variant and accumulated costs. -/
theorem loop (P : MachineState → ℕ → ℕ → List Query → Prop) (Done : MachineState → Prop)
    (μ : MachineState → ℕ) {s : MachineState} (init : P s 0 0 [])
    (body : ∀ t k c qs, Reaches H image s t k c qs → P t k c qs → ¬ Done t →
      ∃ u k' c' qs', Reaches H image t u k' c' qs' ∧ P u (k + k') (c + c') (qs ++ qs') ∧ μ u < μ t) :
    ∃ t k c qs, Reaches H image s t k c qs ∧ P t k c qs ∧ Done t := by
  classical
  suffices h : ∀ n t k c qs, μ t ≤ n → Reaches H image s t k c qs → P t k c qs →
      ∃ t' k' c' qs', Reaches H image s t' k' c' qs' ∧ P t' k' c' qs' ∧ Done t' from
    h _ s 0 0 [] le_rfl (refl s) init
  intro n
  induction n with
  | zero =>
    intro t k c qs hμ hr hp
    by_cases hd : Done t
    · exact ⟨t, k, c, qs, hr, hp, hd⟩
    · obtain ⟨u, _, _, _, _, _, hlt⟩ := body t k c qs hr hp hd
      omega
  | succ n ih =>
    intro t k c qs hμ hr hp
    by_cases hd : Done t
    · exact ⟨t, k, c, qs, hr, hp, hd⟩
    · obtain ⟨u, k', c', qs', hu, hpu, hlt⟩ := body t k c qs hr hp hd
      exact ih u _ _ _ (by omega) (hr.trans hu) hpu

/-- **Iteration over a known sequence of head states.** -/
theorem iterate (st : ℕ → MachineState) (k c : ℕ → ℕ) (qs : ℕ → List Query) (n : ℕ)
    (h : ∀ i < n, Reaches H image (st i) (st (i + 1)) (k i) (c i) (qs i)) :
    Reaches H image (st 0) (st n) (∑ i ∈ Finset.range n, k i) (∑ i ∈ Finset.range n, c i)
      ((List.range n).flatMap qs) := by
  induction n with
  | zero => simpa using refl (st 0)
  | succ n ih =>
    have h' := (ih fun i hi => h i (by omega)).trans (h n (by omega))
    refine h'.of_eq ?_ ?_ ?_
    · rw [Finset.sum_range_succ]
    · rw [Finset.sum_range_succ]
    · rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]

/-- Constant cost per iteration. -/
theorem iterate_const (st : ℕ → MachineState) (k c : ℕ) (qs : ℕ → List Query) (n : ℕ)
    (h : ∀ i < n, Reaches H image (st i) (st (i + 1)) k c (qs i)) :
    Reaches H image (st 0) (st n) (n * k) (n * c) ((List.range n).flatMap qs) :=
  (iterate st (fun _ => k) (fun _ => c) qs n h).of_eq (by simp) (by simp) rfl

end Reaches

end ShrincsGolfCandidate.BigRung.Rv

#print axioms ShrincsGolfCandidate.BigRung.Rv.Reaches.loop
#print axioms ShrincsGolfCandidate.BigRung.Rv.Reaches.iterate
