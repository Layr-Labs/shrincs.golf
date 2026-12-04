import ShrincsGolfCandidate.Wct5.Machine.Helpers

namespace ShrincsGolfCandidate.Wct5.Machine.GroupedSearchSim
open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp OracleSpec
open Scheme Helpers Rv

/-- A digest trial includes one oracle query and pure public decoding. -/
def attempt {α : Type} (q : Nat → Query) (decode : BitVec 256 → Option α) (i : Nat) :
    OracleComp HashSpec (Option α) := do
  let ans ← hQuery (q i)
  return decode ans

/-- Refinement of the first-success search. An unsuccessful last trial reaches the failure
    continuation, encoded by the state invariant at zero remaining trials. -/
theorem search {α : Type} {image : Image} (q : Nat → Query) (decode : BitVec 256 → Option α)
    (Ready : MachineState → Nat → Nat → Prop) (Hit : MachineState → Nat → α → Prop)
    (Fail : MachineState → Prop) (stepBound cycleBound : Nat)
    (exhaust : ∀ s i, Ready s i 0 → Fail s)
    (trial : ∀ s i rem, Ready s i (rem+1) →
      SimRun image s (attempt q decode i) stepBound (fun t value c => c.cycles ≤ cycleBound ∧
        match value with
        | some a => Hit t i a
        | none => Ready t (i+1) rem)) :
    ∀ rem i s, Ready s i rem →
      SimRun image s (searchLoop q decode rem i) (stepBound*rem) (fun t value c =>
        c.cycles ≤ cycleBound*rem ∧ match value with
        | some (idx,a) => Hit t idx a
        | none => Fail t) := by
  intro rem
  induction rem with
  | zero =>
    intro i s h
    simpa only [searchLoop,Nat.mul_zero] using
      (SimRun.of_steps_val (image := image) (none : Option (Nat × α)) (Steps.refl s)).conseq (m₂ := 0)
        (by decide) (by rintro _ _ _ ⟨rfl,rfl,rfl⟩ _; exact ⟨Nat.le_refl _,exhaust _ _ h⟩)
  | succ rem ih =>
    intro i s h
    let tail : Option α → OracleComp HashSpec (Option (Nat × α)) := fun value =>
      match value with
      | some a => pure (some (i,a))
      | none => searchLoop q decode rem (i+1)
    have hfold : searchLoop q decode (rem+1) i = (attempt q decode i >>= tail) := by
      simp [searchLoop,attempt,tail]
      congr 1
    rw [hfold]
    refine (SimRun.bind (trial s i rem h) (ideal₂ := tail) (m₂ := stepBound*rem)
      (P₂ := fun _ _ _ u v c => c.cycles ≤ cycleBound*rem ∧ match v with
        | some (idx,a) => Hit u idx a
        | none => Fail u) ?_).conseq (by rw [Nat.mul_succ]; omega) ?_
    · intro t value c hv _
      cases value with
      | none => exact ih (i+1) t hv.2
      | some a =>
        exact (SimRun.of_steps_val (some (i,a)) (Steps.refl t)).conseq (Nat.zero_le _)
          (by rintro _ _ _ ⟨rfl,rfl,rfl⟩ _; exact ⟨Nat.zero_le _, hv.2⟩)
    · rintro u v c ⟨t,value,c1,c2,h1,_,h2,_,rfl⟩ _
      refine ⟨?_,h2.2⟩
      change c1.cycles+c2.cycles ≤ _
      rw [Nat.mul_succ]
      have := h1.1
      have := h2.1
      omega

end ShrincsGolfCandidate.Wct5.Machine.GroupedSearchSim
