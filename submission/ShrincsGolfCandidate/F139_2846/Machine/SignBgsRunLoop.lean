import ShrincsGolfCandidate.F139_2846.Machine.SignBgsSchedule

namespace ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunLoop

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64 OracleComp
open ShrincsGolfCandidate.F139_2846.Machine.Rv
open ShrincsGolfCandidate.F139_2846.Machine.Base
open ShrincsGolfCandidate.F139_2846.Machine.SignBgsSchedule (row)

/-- Compose a forward row of machine iterations. Each store retains the
completed entries at smaller indices, and the proof keeps the exact query
counts separately from the step and cycle ceilings. -/
theorem run_row {α : Type} (image : Image) (f : Nat → OracleComp HashSpec α)
    (Cursor : Nat → MachineState → Prop) (Written : Nat → MachineState → α → Prop)
    (frame : List (Nat × Nat)) (limit stepBound cycleBound blocks : Nat)
    (iteration : ∀ i < limit, ∀ s, Cursor i s →
      SimRun image s (f i) stepBound (fun t x c =>
        Cursor (i + 1) t ∧ Written i t x ∧ MemEqOutside frame s t ∧
        (∀ j < i, ∀ y, Written j s y → Written j t y) ∧
        c.cycles ≤ cycleBound ∧ c.blocks = blocks ∧ c.calls = blocks)) :
    ∀ n i s, i + n ≤ limit → Cursor i s →
      SimRun image s (row f n i) (n * stepBound) (fun t xs c =>
        Cursor (i + n) t ∧ (∀ j : Fin n, Written (i + j.val) t (xs j)) ∧
        MemEqOutside frame s t ∧ (∀ j < i, ∀ y, Written j s y → Written j t y) ∧
        c.cycles ≤ n * cycleBound ∧ c.blocks = n * blocks ∧ c.calls = n * blocks) := by
  intro n
  induction n with
  | zero =>
    intro i s _ hs
    simp only [row, Nat.zero_mul, Nat.add_zero]
    refine (SimRun.of_steps_val Fin.elim0 (Steps.refl (image := image) s)).conseq le_rfl ?_
    rintro t xs c ⟨rfl, rfl, rfl⟩ _
    exact ⟨hs, fun j => Fin.elim0 j, MemEqOutside.refl _ _, fun _ _ _ h => h, by simp, by simp, by simp⟩
  | succ n ih =>
    intro i s hlim hs
    have hfirst := iteration i (by omega) s hs
    let P₂ (u : MachineState) (x : α) (_ : ExecCost) (t : MachineState)
        (ys : Fin (n + 1) → α) (c₂ : ExecCost) : Prop :=
      ∃ xs : Fin n → α,
        (Cursor (i + 1 + n) t ∧ (∀ j : Fin n, Written (i + 1 + j.val) t (xs j)) ∧
        MemEqOutside frame u t ∧ (∀ j < i + 1, ∀ y, Written j u y → Written j t y) ∧
        c₂.cycles ≤ n * cycleBound ∧ c₂.blocks = n * blocks ∧ c₂.calls = n * blocks) ∧
        ys = Fin.cons x xs
    let k (x : α) : OracleComp HashSpec (Fin (n + 1) → α) :=
      row f n (i + 1) >>= fun xs => pure (Fin.cons x xs)
    change SimRun image s (f i >>= k) _ _
    have hsteps : stepBound + n * stepBound ≤ (n + 1) * stepBound := by
      rw [Nat.succ_mul, Nat.add_comm]
    refine SimRun.conseq
      (SimRun.bind (ideal₁ := f i) (ideal₂ := k) (m₁ := stepBound)
        (m₂ := n * stepBound) (P₂ := P₂) hfirst ?_) hsteps ?_
    · intro u x c hu _
      intro fuel hf β cont R hcont
      rw [bind_assoc]
      apply ih (i + 1) u (by omega) hu.1 fuel hf (fun xs => pure (Fin.cons x xs) >>= cont) R
      intro t xs c₂ hpost hk
      simpa only [pure_bind] using hcont t (Fin.cons x xs) c₂ ⟨xs, hpost, rfl⟩ hk
    ·
      rintro t ys c ⟨u, x, c₁, c₂, ⟨_, hx, hm₁, hk₁, hc₁, hb₁, ha₁⟩, _,
        ⟨xs, ⟨ht, hxs, hm₂, hk₂, hc₂, hb₂, ha₂⟩, rfl⟩, _, rfl⟩ _
      refine ⟨by rwa [show i + (n + 1) = i + 1 + n by omega], ?_, hm₁.trans hm₂,
        fun j hj y hy => hk₂ j (by omega) y (hk₁ j hj y hy), ?_, ?_, ?_⟩
      · intro j
        refine Fin.cases ?_ (fun k => ?_) j
        · simpa only [Fin.cons_zero, Fin.val_zero, Nat.add_zero] using hk₂ i (by omega) x hx
        · simpa only [Fin.cons_succ, Fin.val_succ, Nat.add_assoc, Nat.add_comm 1 k.val] using hxs k
      · simp only [ExecCost.add, Nat.succ_mul]
        omega
      · simp only [ExecCost.add, hb₁, hb₂, Nat.succ_mul, Nat.add_comm]
      · simp only [ExecCost.add, ha₁, ha₂, Nat.succ_mul, Nat.add_comm]

end ShrincsGolfCandidate.F139_2846.Machine.SignBgsRunLoop
