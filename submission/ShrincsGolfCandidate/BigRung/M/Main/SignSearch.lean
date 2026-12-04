/-
M.Main.SignSearch (SIGN-M). The retry searches of the sign image (the message-digest search with its
25-bit counter and the four layer-digest searches with their 23-bit counters), abstractly:

* `Search.run` — the machine side. A search loop whose head state for counter `n` satisfies `Hd n`, whose
  try `n < N` asks exactly the one input `inp n` and then either leaves through the accepting exit (`Ok n`,
  when `Acc n`) or comes back to the head with counter `n + 1`, and whose head at `n = N` leaves through the
  failure exit (`Fail`), runs as one of two things: every try rejected and the failure exit reached after
  the `N` inputs `inp 0, ..., inp (N-1)` in order; or a first accepted try `n < N`, every earlier try
  rejected, the accepting exit reached after the `n + 1` inputs `inp 0, ..., inp n`. Costs are the sums of
  the per-try costs (data-dependent: `K n`, `C n` may depend on the answer of try `n`). A while rule with a
  data-dependent exit and variant `N - n`.
* `Search.spec_none`, `Search.spec_some` — the functional side: `Spec.search inp acc 0 N` under one hash
  function returns `none` / `some (n, x)` and asks exactly the same inputs in the same order.

Together they give, for each search of `Spec.sign`, the same result and the same oracle inputs, every
rejected try included.
-/
import ShrincsGolfCandidate.BigRung.Rv.Loop
import ShrincsGolfCandidate.BigRung.Spec.Sign

namespace ShrincsGolfCandidate.BigRung.M.Main.Search

open ShrincsGolf ShrincsGolf.Riscv RiscvZkvm.Rv64
open ShrincsGolfCandidate.BigRung.Rv (Reaches)

/-! ### Machine side -/

section Machine

variable {H : Hash} {image : Image}

/-- **The search loop.** See the module header. -/
theorem run (N : ℕ) (inp : ℕ → Query) (Acc : ℕ → Prop) (K C : ℕ → ℕ)
    (Hd : ℕ → MachineState → Prop) (Ok : ℕ → MachineState → Prop) (Fail : MachineState → Prop)
    (kf cf : ℕ)
    (hacc : ∀ n < N, ∀ u, Hd n u → Acc n → ∃ v, Reaches H image u v (K n) (C n) [inp n] ∧ Ok n v)
    (hrej : ∀ n < N, ∀ u, Hd n u → ¬ Acc n →
      ∃ v, Reaches H image u v (K n) (C n) [inp n] ∧ Hd (n + 1) v)
    (hfail : ∀ u, Hd N u → ∃ v, Reaches H image u v kf cf [] ∧ Fail v)
    {s : MachineState} (h0 : Hd 0 s) :
    ((∀ j < N, ¬ Acc j) ∧ ∃ v, Reaches H image s v (∑ j ∈ Finset.range N, K j + kf)
        (∑ j ∈ Finset.range N, C j + cf) ((List.range N).map inp) ∧ Fail v) ∨
    (∃ n < N, Acc n ∧ (∀ j < n, ¬ Acc j) ∧ ∃ v, Reaches H image s v (∑ j ∈ Finset.range (n + 1), K j)
        (∑ j ∈ Finset.range (n + 1), C j) ((List.range (n + 1)).map inp) ∧ Ok n v) := by
  classical
  -- Invariant at the head with counter `m`: earlier tries rejected, costs and inputs summed.
  suffices h : ∀ d m u, N - m = d → m ≤ N → Hd m u → (∀ j < m, ¬ Acc j) →
      Reaches H image s u (∑ j ∈ Finset.range m, K j) (∑ j ∈ Finset.range m, C j)
        ((List.range m).map inp) →
      ((∀ j < N, ¬ Acc j) ∧ ∃ v, Reaches H image s v (∑ j ∈ Finset.range N, K j + kf)
          (∑ j ∈ Finset.range N, C j + cf) ((List.range N).map inp) ∧ Fail v) ∨
      (∃ n < N, Acc n ∧ (∀ j < n, ¬ Acc j) ∧ ∃ v, Reaches H image s v
          (∑ j ∈ Finset.range (n + 1), K j) (∑ j ∈ Finset.range (n + 1), C j)
          ((List.range (n + 1)).map inp) ∧ Ok n v) from
    h _ 0 s rfl (Nat.zero_le _) h0 (fun _ h => absurd h (Nat.not_lt_zero _)) (by simpa using Reaches.refl s)
  intro d
  induction d with
  | zero =>
    intro m u hd hm hu hrej' r
    have hmN : m = N := by omega
    subst hmN
    obtain ⟨v, rv, hv⟩ := hfail u hu
    exact Or.inl ⟨hrej', v, (r.trans rv).of_eq rfl rfl (by simp), hv⟩
  | succ d ih =>
    intro m u hd hm hu hrej' r
    have hmN : m < N := by omega
    by_cases ha : Acc m
    · obtain ⟨v, rv, hv⟩ := hacc m hmN u hu ha
      refine Or.inr ⟨m, hmN, ha, hrej', v, (r.trans rv).of_eq ?_ ?_ ?_, hv⟩
      · rw [Finset.sum_range_succ]
      · rw [Finset.sum_range_succ]
      · rw [List.range_succ, List.map_append]; rfl
    · obtain ⟨v, rv, hv⟩ := hrej m hmN u hu ha
      refine ih (m + 1) v (by omega) hmN hv (fun j hj => ?_) ((r.trans rv).of_eq ?_ ?_ ?_)
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
        · exact hrej' j hj
        · exact ha
      · rw [Finset.sum_range_succ]
      · rw [Finset.sum_range_succ]
      · rw [List.range_succ, List.map_append]; rfl

end Machine

/-! ### Functional side -/

section Spec

open ShrincsGolfCandidate.BigRung.Spec

variable (hash : Hash) {α : Type} (inp : ℕ → Query) (acc : BitVec 256 → Option α)

theorem range_shift (ctr m : ℕ) :
    inp ctr :: (List.range m).map (fun j => inp (ctr + 1 + j)) =
      (List.range (m + 1)).map fun j => inp (ctr + j) := by
  rw [List.range_succ_eq_map, List.map_cons, List.map_map]
  congr 1
  apply List.map_congr_left; intro j _
  simp only [Function.comp, Nat.succ_eq_add_one]; congr 1; omega

theorem spec_none_from (ctr fuel : ℕ) (h : ∀ j < fuel, acc (hash (inp (ctr + j))) = none) :
    eval hash (search inp acc ctr fuel) = none ∧
      qtrace hash (search inp acc ctr fuel) = (List.range fuel).map fun j => inp (ctr + j) := by
  induction fuel generalizing ctr with
  | zero => simp [search]
  | succ fuel ih =>
    have h0 : acc (hash (inp ctr)) = none := by simpa using h 0 (by omega)
    obtain ⟨e1, e2⟩ := ih (ctr + 1) fun j hj => by
      rw [show ctr + 1 + j = ctr + (j + 1) by omega]; exact h (j + 1) (by omega)
    simp only [search]
    refine ⟨?_, ?_⟩
    · rw [eval_ask_bind, h0]; exact e1
    · rw [qtrace_ask_bind, h0]; simp only
      rw [e2, range_shift]

theorem spec_some_from (ctr fuel n : ℕ) (hn : n < fuel) (x : α)
    (hx : acc (hash (inp (ctr + n))) = some x) (h : ∀ j < n, acc (hash (inp (ctr + j))) = none) :
    eval hash (search inp acc ctr fuel) = some (ctr + n, x) ∧
      qtrace hash (search inp acc ctr fuel) = (List.range (n + 1)).map fun j => inp (ctr + j) := by
  induction n generalizing ctr fuel with
  | zero =>
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    simp only [Nat.add_zero] at hx
    simp only [search]
    refine ⟨?_, ?_⟩
    · rw [eval_ask_bind, hx]; rfl
    · rw [qtrace_ask_bind, hx]; simp
  | succ n ih =>
    obtain ⟨f, rfl⟩ : ∃ f, fuel = f + 1 := ⟨fuel - 1, by omega⟩
    have h0 : acc (hash (inp ctr)) = none := by simpa using h 0 (by omega)
    obtain ⟨e1, e2⟩ := ih (ctr + 1) f (by omega)
      (by rw [show ctr + 1 + n = ctr + (n + 1) by omega]; exact hx)
      fun j hj => by rw [show ctr + 1 + j = ctr + (j + 1) by omega]; exact h (j + 1) (by omega)
    simp only [search]
    refine ⟨?_, ?_⟩
    · rw [eval_ask_bind, h0]; simp only; rw [e1, show ctr + 1 + n = ctr + (n + 1) by omega]
    · rw [qtrace_ask_bind, h0]; simp only
      rw [e2, range_shift]

/-- A search from counter 0 in which every try is rejected: `none`, the `N` inputs in order. -/
theorem spec_none (N : ℕ) (h : ∀ j < N, acc (hash (inp j)) = none) :
    eval hash (search inp acc 0 N) = none ∧ qtrace hash (search inp acc 0 N) = (List.range N).map inp := by
  have := spec_none_from hash inp acc 0 N (fun j hj => by rw [Nat.zero_add]; exact h j hj)
  simpa using this

/-- A search from counter 0 whose first accepted try is `n`: `some (n, x)`, the `n + 1` inputs in order. -/
theorem spec_some (N n : ℕ) (hn : n < N) (x : α) (hx : acc (hash (inp n)) = some x)
    (h : ∀ j < n, acc (hash (inp j)) = none) :
    eval hash (search inp acc 0 N) = some (n, x) ∧
      qtrace hash (search inp acc 0 N) = (List.range (n + 1)).map inp := by
  have := spec_some_from hash inp acc 0 N n hn x (by rw [Nat.zero_add]; exact hx) (fun j hj => by rw [Nat.zero_add]; exact h j hj)
  simpa using this

end Spec

end ShrincsGolfCandidate.BigRung.M.Main.Search

#print axioms ShrincsGolfCandidate.BigRung.M.Main.Search.run
#print axioms ShrincsGolfCandidate.BigRung.M.Main.Search.spec_none
#print axioms ShrincsGolfCandidate.BigRung.M.Main.Search.spec_some
