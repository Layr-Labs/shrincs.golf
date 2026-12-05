import ShrincsGolfCandidate.Bgs4.TopCache

namespace ShrincsGolfCandidate.Bgs4.TopCache

open ShrincsGolf OracleComp OracleSpec ShrincsGolfCandidate.Bgs4

variable (oracle : Hash)
variable (leaf : Nat → OracleComp HashSpec (BitVec 256))
variable (pair : Nat → Nat → Node → Node → OracleComp HashSpec (BitVec 256))
variable (height : Nat)

theorem eval_buildCached_fst (h base : Nat) (cache : Table) :
    (evalWithAnswerFn oracle (buildCached leaf pair height h base cache)).1 =
      evalWithAnswerFn oracle (build leaf pair h base) := by
  have he := congrArg (evalWithAnswerFn oracle)
    (buildCached_bind_root leaf pair height h base cache (fun x => pure x))
  simpa only [evalWithAnswerFn_bind, evalWithAnswerFn_pure] using he

def InSubtree (h base : Nat) (key : Nat × Nat) : Prop :=
  key.1 ≤ h ∧ key.2 / 2 ^ (h - key.1) = base

theorem inSubtree_root (h base : Nat) : InSubtree h base (h, base) := by
  simp [InSubtree]

theorem inSubtree_parent {h base : Nat} {key : Nat × Nat} {b : Nat} (hb : b < 2)
    (hk : InSubtree h (2 * base + b) key) : InSubtree (h + 1) base key := by
  refine ⟨by have := hk.1; omega, ?_⟩
  have hl := hk.1
  rw [show h + 1 - key.1 = (h - key.1) + 1 by omega, pow_succ,
    ← Nat.div_div_eq_div_mul, hk.2]
  omega

theorem eval_buildCached_preserves : ∀ h base cache key, ¬ InSubtree h base key →
    (evalWithAnswerFn oracle (buildCached leaf pair height h base cache)).2 key = cache key := by
  intro h
  induction h with
  | zero =>
    intro base cache key hn
    simp only [buildCached, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
    have hne : key ≠ (0, base) := fun he => hn (he ▸ inSubtree_root 0 base)
    rw [Function.update_of_ne hne]
  | succ h ih =>
    intro base cache key hn
    have hl : ¬ InSubtree h (2 * base) key := by
      intro hk
      apply hn
      exact inSubtree_parent (b := 0) (by decide) (by simpa using hk)
    have hr : ¬ InSubtree h (2 * base + 1) key :=
      fun hk => hn (inSubtree_parent (by decide) hk)
    have hne : key ≠ (h + 1, base) := fun he => hn (he ▸ inSubtree_root _ _)
    simp only [buildCached, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
    rw [Function.update_of_ne hne, ih _ _ _ hr, ih _ _ _ hl]

theorem eval_buildCached_correct : ∀ h base cache key, InSubtree h base key →
    (evalWithAnswerFn oracle (buildCached leaf pair height h base cache)).2 key =
      merkleNodeOf (evalWithAnswerFn oracle (build leaf pair key.1 key.2)) := by
  intro h
  induction h with
  | zero =>
    intro base cache key hk
    have he : key = (0, base) := by
      rcases key with ⟨j, i⟩
      simp only [InSubtree, Nat.le_zero_eq, Nat.zero_sub, pow_zero, Nat.div_one] at hk
      exact Prod.ext hk.1 hk.2
    subst key
    simp only [buildCached, build, evalWithAnswerFn_bind, evalWithAnswerFn_pure,
      Function.update_self]
  | succ h ih =>
    intro base cache key hk
    by_cases hj : key.1 = h + 1
    · have he : key = (h + 1, base) := by
        apply Prod.ext hj
        simpa [InSubtree, hj] using hk.2
      subst key
      simp only [buildCached, build, evalWithAnswerFn_bind, evalWithAnswerFn_pure,
        Function.update_self, eval_buildCached_fst]
    · have hj' : key.1 ≤ h := by have := hk.1; omega
      have hne : key ≠ (h + 1, base) := fun he => hj (congrArg Prod.fst he)
      have hq : key.2 / 2 ^ (h - key.1) / 2 = base := by
        have hh := hk.2
        rwa [show h + 1 - key.1 = (h - key.1) + 1 by omega, pow_succ,
          ← Nat.div_div_eq_div_mul] at hh
      have hside : key.2 / 2 ^ (h - key.1) = 2 * base ∨
          key.2 / 2 ^ (h - key.1) = 2 * base + 1 := by omega
      simp only [buildCached, evalWithAnswerFn_bind, evalWithAnswerFn_pure]
      rw [Function.update_of_ne hne]
      rcases hside with hl | hr
      · rw [eval_buildCached_preserves oracle leaf pair height h (2 * base + 1) _ key
          (by intro hc; have := hc.2; omega)]
        exact ih _ _ key ⟨hj', hl⟩
      · exact ih _ _ key ⟨hj', hr⟩

end ShrincsGolfCandidate.Bgs4.TopCache
