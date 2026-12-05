import ShrincsGolfCandidate.Bgs4.Ext2899.D180.BgsLocalDefs

/-! Coverage in one V5 owner tree. -/

namespace ShrincsGolfCandidate.RhoB2.V5

open scoped BigOperators
open Finset

export Bgs4.Ext2899.D180.BgsLocal (sharesPrefix divergesAt)
/-- Requirement `i` of target `(ℓ, x)` is covered by prior `(ℓ', y)` (digit vectors). -/
def reqV (t p : Fin 32 × (Fin 6 → ℕ)) (i : Fin 6) : Prop :=
  if hi : i.val < 5 then
    divergesAt ⟨i.val, hi⟩ p.1 t.1 ∨ (sharesPrefix (i.val + 1) p.1 t.1 ∧ t.2 i ≤ p.2 i)
  else
    p.1 = t.1 ∧ t.2 i ≤ p.2 i

instance (t p : Fin 32 × (Fin 6 → ℕ)) (i : Fin 6) : Decidable (reqV t p i) := by
  unfold reqV; infer_instance

/-- A (leaf, codeword) pair. -/
abbrev LR (C : Type) := Fin 32 × C

section Defs

variable {C : Type} [Fintype C] [DecidableEq C]

/-- Requirement rule on (leaf, codeword) pairs. -/
def req (dig : C → Fin 6 → ℕ) (t p : LR C) (i : Fin 6) : Prop :=
  reqV (t.1, dig t.2) (p.1, dig p.2) i

instance (dig : C → Fin 6 → ℕ) (t p : LR C) (i : Fin 6) : Decidable (req dig t p i) := by
  unfold req; infer_instance

/-- One-layer cover of target `t` by priors `p` indexed by any finite type (all in `t`'s tree). -/
def covAll (dig : C → Fin 6 → ℕ) {ι : Type*} (t : LR C) (p : ι → LR C) : Prop :=
  ∀ i : Fin 6, ∃ a, req dig t (p a) i

instance (dig : C → Fin 6 → ℕ) {ι : Type*} [Fintype ι] (t : LR C) (p : ι → LR C) :
    Decidable (covAll dig t p) := by
  unfold covAll; infer_instance

/-- One-layer cover of target `t` by the priors of `A ⊆ Fin q`. -/
def covIn (dig : C → Fin 6 → ℕ) {q : ℕ} (t : LR C) (A : Finset (Fin q)) (p : Fin q → LR C) : Prop :=
  ∀ i : Fin 6, ∃ a ∈ A, req dig t (p a) i

instance (dig : C → Fin 6 → ℕ) {q : ℕ} (t : LR C) (A : Finset (Fin q)) (p : Fin q → LR C) :
    Decidable (covIn dig t A p) := by
  unfold covIn; infer_instance

/-- Prior indices whose leaf is ℓ. -/
def nextSet {q : ℕ} (p : Fin q → LR C) (ℓ : Fin 32) : Finset (Fin q) :=
  univ.filter fun a => (p a).1 = ℓ

end Defs

end ShrincsGolfCandidate.RhoB2.V5
