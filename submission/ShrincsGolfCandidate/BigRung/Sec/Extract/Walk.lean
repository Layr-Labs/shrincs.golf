/-
EXT stream (extraction / classification). Chains at the level of abstract step functions.

A chain is a step function `f : ℕ → α → α` (the argument is the position of the INPUT value, as in the
chain word `CW(c, p)` of `big/SPEC.md` section 3) and a start value; `chainVal f s p` is the honest value
at position `p`. The verifier walks `n` steps from a transmitted value (`walk`), making the calls
`walkCalls`.

`walk_eq_chainVal_cases` is the backward induction of `big/SECURITY.md` section 4 step 1 for one chain:
a walk that ends on the honest value either started on the honest value (then every call is on the honest
value of its position), or exactly one of its calls is a second preimage (its input is not the honest
value of its position, its output is the honest value of the next position). Nothing here is a
probability, and no property of `f` is assumed.
-/
import Mathlib.Data.List.Basic
import Mathlib.Logic.ExistsUnique

namespace ShrincsGolfCandidate.BigRung.Sec.Extract

variable {α : Type*}

/-! ### Walks and honest chain values -/

/-- `walk f p n v`: `n` chain steps from position `p`, starting on the value `v`; the result is at
position `p + n`. -/
def walk (f : ℕ → α → α) : ℕ → ℕ → α → α
  | _, 0, v => v
  | p, n + 1, v => walk f (p + 1) n (f p v)

@[simp] theorem walk_zero (f : ℕ → α → α) (p : ℕ) (v : α) : walk f p 0 v = v := rfl

theorem walk_succ (f : ℕ → α → α) (p n : ℕ) (v : α) :
    walk f p (n + 1) v = walk f (p + 1) n (f p v) := rfl

/-- The last step of a walk. -/
theorem walk_succ_last (f : ℕ → α → α) (p n : ℕ) (v : α) :
    walk f p (n + 1) v = f (p + n) (walk f p n v) := by
  induction n generalizing p v with
  | zero => rfl
  | succ n ih =>
    rw [walk_succ, ih, walk_succ]
    congr 1
    omega

theorem walk_add (f : ℕ → α → α) (p m n : ℕ) (v : α) :
    walk f p (m + n) v = walk f (p + m) n (walk f p m v) := by
  induction m generalizing p v with
  | zero => rw [Nat.zero_add, Nat.add_zero, walk_zero]
  | succ m ih =>
    rw [Nat.succ_add, walk_succ, ih, walk_succ]
    congr 1
    omega

/-- The honest value at position `p` of the chain that starts on `s` at position 0. -/
def chainVal (f : ℕ → α → α) (s : α) (p : ℕ) : α := walk f 0 p s

@[simp] theorem chainVal_zero (f : ℕ → α → α) (s : α) : chainVal f s 0 = s := rfl

theorem chainVal_succ (f : ℕ → α → α) (s : α) (p : ℕ) :
    chainVal f s (p + 1) = f p (chainVal f s p) := by
  unfold chainVal
  rw [walk_succ_last, Nat.zero_add]

/-- Walking from an honest value stays on the honest chain. -/
theorem walk_chainVal (f : ℕ → α → α) (s : α) (p n : ℕ) :
    walk f p n (chainVal f s p) = chainVal f s (p + n) := by
  unfold chainVal
  rw [walk_add, Nat.zero_add]

/-- Honesty propagates forward along a walk. -/
theorem walk_honest_of_le {f : ℕ → α → α} {s : α} {p : ℕ} {v : α} {t t' : ℕ}
    (h : walk f p t v = chainVal f s (p + t)) (htt' : t ≤ t') :
    walk f p t' v = chainVal f s (p + t') := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le htt'
  rw [walk_add, h, walk_chainVal, Nat.add_assoc]

/-! ### The calls of a walk -/

/-- One chain-step call: the position of its input value and the input value. -/
structure StepCall (α : Type*) where
  /-- position of the input value -/
  pos : ℕ
  /-- the input value -/
  val : α

/-- The step calls of a walk, in order. -/
def walkCalls (f : ℕ → α → α) : ℕ → ℕ → α → List (StepCall α)
  | _, 0, _ => []
  | p, n + 1, v => ⟨p, v⟩ :: walkCalls f (p + 1) n (f p v)

theorem mem_walkCalls {f : ℕ → α → α} {p n : ℕ} {v : α} {c : StepCall α} :
    c ∈ walkCalls f p n v ↔ ∃ t, t < n ∧ c = ⟨p + t, walk f p t v⟩ := by
  induction n generalizing p v with
  | zero => simp [walkCalls]
  | succ n ih =>
    simp only [walkCalls, List.mem_cons, ih]
    constructor
    · rintro (rfl | ⟨t, ht, rfl⟩)
      · exact ⟨0, by omega, rfl⟩
      · refine ⟨t + 1, by omega, ?_⟩
        rw [walk_succ]
        congr 1
        omega
    · rintro ⟨t, ht, rfl⟩
      cases t with
      | zero => exact Or.inl rfl
      | succ t =>
        refine Or.inr ⟨t, by omega, ?_⟩
        rw [walk_succ]
        congr 1
        omega

theorem length_walkCalls (f : ℕ → α → α) (p n : ℕ) (v : α) : (walkCalls f p n v).length = n := by
  induction n generalizing p v with
  | zero => rfl
  | succ n ih => simp [walkCalls, ih]

/-- Every call of a walk of `n` steps from position `p` has its position in `[p, p + n)`. -/
theorem pos_of_mem_walkCalls {f : ℕ → α → α} {p n : ℕ} {v : α} {c : StepCall α}
    (hc : c ∈ walkCalls f p n v) : p ≤ c.pos ∧ c.pos < p + n := by
  obtain ⟨t, ht, rfl⟩ := mem_walkCalls.1 hc
  exact ⟨Nat.le_add_right _ _, by show p + t < p + n; omega⟩

/-! ### Events of a chain-step call with respect to the honest chain -/

/-- The call is on the honest value of its position. -/
def StepCall.Honest (f : ℕ → α → α) (s : α) (c : StepCall α) : Prop := c.val = chainVal f s c.pos

/-- **Second preimage** at a chain-step call (`big/SECURITY.md` section 3, rows OSTEP / FSTEP / FGSTEP,
event (a)): the value differs from the honest value at this position and the output equals the honest
next value. -/
def StepCall.SecondPreimage (f : ℕ → α → α) (s : α) (c : StepCall α) : Prop :=
  c.val ≠ chainVal f s c.pos ∧ f c.pos c.val = chainVal f s (c.pos + 1)

theorem StepCall.not_honest_of_secondPreimage {f : ℕ → α → α} {s : α} {c : StepCall α}
    (h : c.SecondPreimage f s) : ¬ c.Honest f s := h.1

/-- An honest call outputs the honest next value. -/
theorem StepCall.Honest.output {f : ℕ → α → α} {s : α} {c : StepCall α} (h : c.Honest f s) :
    f c.pos c.val = chainVal f s (c.pos + 1) := by
  rw [chainVal_succ, ← h]

/-! ### Chain binding -/

/-- **Chain binding.** A walk of `n` steps from position `p` that ends on the honest value of position
`p + n` started on the honest value of position `p`, or one of its steps maps a value that is not the
honest value of its position to the honest value of the next position. -/
theorem walk_eq_chainVal_cases (f : ℕ → α → α) (s : α) (p n : ℕ) (v : α)
    (h : walk f p n v = chainVal f s (p + n)) :
    v = chainVal f s p ∨
      ∃ t, t < n ∧ walk f p t v ≠ chainVal f s (p + t) ∧
        f (p + t) (walk f p t v) = chainVal f s (p + t + 1) := by
  induction n with
  | zero => exact Or.inl h
  | succ n ih =>
    rw [walk_succ_last] at h
    by_cases hn : walk f p n v = chainVal f s (p + n)
    · rcases ih hn with h0 | ⟨t, ht, hne, heq⟩
      · exact Or.inl h0
      · exact Or.inr ⟨t, by omega, hne, heq⟩
    · exact Or.inr ⟨n, by omega, hn, h⟩

/-- The second-preimage step of a walk is unique: before it no value of the walk is honest, after it
every value is. -/
theorem walk_secondPreimage_unique {f : ℕ → α → α} {s : α} {p : ℕ} {v : α} {t t' : ℕ}
    (ht : walk f p t v ≠ chainVal f s (p + t) ∧ f (p + t) (walk f p t v) = chainVal f s (p + t + 1))
    (ht' : walk f p t' v ≠ chainVal f s (p + t') ∧
      f (p + t') (walk f p t' v) = chainVal f s (p + t' + 1)) : t = t' := by
  have key : ∀ {a b : ℕ}, f (p + a) (walk f p a v) = chainVal f s (p + a + 1) →
      walk f p b v ≠ chainVal f s (p + b) → ¬ a < b := by
    intro a b ha hb hab
    have hnext : walk f p (a + 1) v = chainVal f s (p + (a + 1)) := by
      rw [walk_succ_last]
      exact ha
    exact hb (walk_honest_of_le hnext hab)
  have h1 := key ht.2 ht'.1
  have h2 := key ht'.2 ht.1
  omega

/-- **Chain binding, on the calls of the walk.** If the walk ends on the honest value, then either every
call is on the honest value of its position (and the transmitted value is the honest value of position
`p`), or some call of the walk is a second preimage. -/
theorem walkCalls_cases (f : ℕ → α → α) (s : α) (p n : ℕ) (v : α)
    (h : walk f p n v = chainVal f s (p + n)) :
    (v = chainVal f s p ∧ ∀ c ∈ walkCalls f p n v, c.Honest f s) ∨
      ∃ c ∈ walkCalls f p n v, c.SecondPreimage f s := by
  rcases walk_eq_chainVal_cases f s p n v h with h0 | ⟨t, ht, hne, heq⟩
  · refine Or.inl ⟨h0, fun c hc => ?_⟩
    obtain ⟨t, -, rfl⟩ := mem_walkCalls.1 hc
    show walk f p t v = chainVal f s (p + t)
    rw [h0, walk_chainVal]
  · exact Or.inr ⟨⟨p + t, walk f p t v⟩, mem_walkCalls.2 ⟨t, ht, rfl⟩, hne, heq⟩

/-- Exactly one second-preimage step when the transmitted value is not honest. -/
theorem walk_existsUnique_secondPreimage (f : ℕ → α → α) (s : α) (p n : ℕ) (v : α)
    (h : walk f p n v = chainVal f s (p + n)) (hv : v ≠ chainVal f s p) :
    ∃! t, t < n ∧ walk f p t v ≠ chainVal f s (p + t) ∧
      f (p + t) (walk f p t v) = chainVal f s (p + t + 1) := by
  rcases walk_eq_chainVal_cases f s p n v h with h0 | ⟨t, ht, hne, heq⟩
  · exact absurd h0 hv
  · exact ⟨t, ⟨ht, hne, heq⟩, fun t' ht' => walk_secondPreimage_unique ⟨ht'.2.1, ht'.2.2⟩ ⟨hne, heq⟩⟩

/-- The first call of a walk of at least one step is the call on the transmitted value. -/
theorem head_mem_walkCalls (f : ℕ → α → α) (p n : ℕ) (v : α) (hn : 0 < n) :
    (⟨p, v⟩ : StepCall α) ∈ walkCalls f p n v :=
  mem_walkCalls.2 ⟨0, hn, rfl⟩

/-! ### A list fact used to speak of "the first event" of a trace -/

/-- If some element of a list satisfies `p`, the list splits at the first such element. -/
theorem exists_first_of_exists_mem {β : Type*} (p : β → Prop) (l : List β) (h : ∃ c ∈ l, p c) :
    ∃ pre c post, l = pre ++ c :: post ∧ p c ∧ ∀ x ∈ pre, ¬ p x := by
  classical
  induction l with
  | nil =>
    obtain ⟨c, hc, -⟩ := h
    simp at hc
  | cons a l ih =>
    by_cases ha : p a
    · exact ⟨[], a, l, rfl, ha, by simp⟩
    · obtain ⟨c, hc, hpc⟩ := h
      have hcl : c ∈ l := by
        rcases List.mem_cons.1 hc with rfl | hcl
        · exact absurd hpc ha
        · exact hcl
      obtain ⟨pre, c', post, rfl, hpc', hpre⟩ := ih ⟨c, hcl, hpc⟩
      refine ⟨a :: pre, c', post, rfl, hpc', fun x hx => ?_⟩
      rcases List.mem_cons.1 hx with rfl | hx'
      · exact ha
      · exact hpre x hx'

end ShrincsGolfCandidate.BigRung.Sec.Extract

#print axioms ShrincsGolfCandidate.BigRung.Sec.Extract.walk_eq_chainVal_cases
#print axioms ShrincsGolfCandidate.BigRung.Sec.Extract.walkCalls_cases
#print axioms ShrincsGolfCandidate.BigRung.Sec.Extract.walk_existsUnique_secondPreimage
