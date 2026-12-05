import ShrincsGolfCandidate.Bgs4.TopCacheScheme

/-! A bottom-up cache traversal for the machine. A row only reads the completed
previous row, so its actions can close over that immutable row. -/
namespace ShrincsGolfCandidate.Bgs4.TopCacheRows
open ShrincsGolf OracleComp OracleSpec ShrincsGolfCandidate.Bgs4 Scheme TopCache
set_option maxRecDepth 8000
set_option maxHeartbeats 1000000

def row (act : Nat → OracleComp HashSpec Node) (level : Nat) : Nat → Nat → Table → OracleComp HashSpec Table
  | 0, _, cache => pure cache
  | fuel + 1, i, cache => do
      let nd ← act i
      row act level fuel (i + 1) (Function.update cache (level, i) nd)

theorem eval_row (h : Hash) (act : Nat → OracleComp HashSpec Node) (level : Nat) :
    ∀ fuel start cache key,
      evalWithAnswerFn h (row act level fuel start cache) key =
        if key.1 = level ∧ start ≤ key.2 ∧ key.2 < start + fuel then evalWithAnswerFn h (act key.2)
        else cache key := by
  intro fuel
  induction fuel with
  | zero => intro start cache key; simp [row]
  | succ fuel ih =>
    intro start cache key
    simp only [row, evalWithAnswerFn_bind, ih]
    by_cases hk : key = (level, start)
    · subst key
      simp only [Function.update_self, if_neg (show ¬ (level = level ∧ start + 1 ≤ start ∧ start < start + 1 + fuel) by omega)]
      simp
    · rw [Function.update_of_ne hk]
      have he : (key.1 = level ∧ start + 1 ≤ key.2 ∧ key.2 < start + 1 + fuel) ↔
          (key.1 = level ∧ start ≤ key.2 ∧ key.2 < start + (fuel + 1)) := by
        have hne : key.1 ≠ level ∨ key.2 ≠ start := by
          by_contra hn; push_neg at hn; exact hk (Prod.ext hn.1 hn.2)
        omega
      by_cases hp : key.1 = level ∧ start ≤ key.2 ∧ key.2 < start + (fuel + 1)
      · rw [if_pos (he.mpr hp), if_pos hp]
      · rw [if_neg (fun hc => hp (he.mp hc)), if_neg hp]

def parentAction (pair : Nat → Nat → Node → Node → OracleComp HashSpec (BitVec 256))
    (cache : Table) (level i : Nat) : OracleComp HashSpec Node := do
  let ans ← pair i level (cache (level, 2 * i)) (cache (level, 2 * i + 1))
  pure (merkleNodeOf ans)

def layers (pair : Nat → Nat → Node → Node → OracleComp HashSpec (BitVec 256))
    (height : Nat) : Nat → Nat → Table → OracleComp HashSpec Table
  | 0, _, cache => pure cache
  | fuel + 1, level, cache => do
      let next ← row (parentAction pair cache level) (level + 1) (2 ^ (height - (level + 1))) 0 cache
      layers pair height fuel (level + 1) next

def buildRows (leaf : Nat → OracleComp HashSpec (BitVec 256))
    (pair : Nat → Nat → Node → Node → OracleComp HashSpec (BitVec 256)) (height : Nat) :
    OracleComp HashSpec Table := do
  let cache ← row (fun i => merkleNodeOf <$> leaf i) 0 (2 ^ height) 0 (fun _ => 0)
  layers pair height height 0 cache

def CorrectThrough (h : Hash) (leaf : Nat → OracleComp HashSpec (BitVec 256))
    (pair : Nat → Nat → Node → Node → OracleComp HashSpec (BitVec 256))
    (height level : Nat) (cache : Table) : Prop :=
  ∀ k i, k ≤ level → i < 2 ^ (height - k) →
    cache (k, i) = merkleNodeOf (evalWithAnswerFn h (TopCache.build leaf pair k i))

theorem row_parent_correct (h : Hash) (leaf : Nat → OracleComp HashSpec (BitVec 256))
    (pair : Nat → Nat → Node → Node → OracleComp HashSpec (BitVec 256))
    (height level : Nat) (cache : Table) (hl : level < height)
    (hc : CorrectThrough h leaf pair height level cache) :
    CorrectThrough h leaf pair height (level + 1)
      (evalWithAnswerFn h (row (parentAction pair cache level) (level + 1) (2 ^ (height - (level + 1))) 0 cache)) := by
  intro k i hk hi
  rw [eval_row]
  by_cases he : k = level + 1
  · subst k
    rw [if_pos (by simp; exact hi)]
    have hpow : 2 ^ (height - level) = 2 * 2 ^ (height - (level + 1)) := by
      rw [show height - level = (height - (level + 1)) + 1 by omega, pow_succ, Nat.mul_comm]
    have h0 : 2 * i < 2 ^ (height - level) := by rw [hpow]; omega
    have h1 : 2 * i + 1 < 2 ^ (height - level) := by rw [hpow]; omega
    simp only [parentAction, TopCache.build, evalWithAnswerFn_bind, evalWithAnswerFn_pure,
      hc level (2 * i) le_rfl h0, hc level (2 * i + 1) le_rfl h1]
  · rw [if_neg (by simp [he])]
    exact hc k i (by omega) hi

theorem layers_correct (h : Hash) (leaf : Nat → OracleComp HashSpec (BitVec 256))
    (pair : Nat → Nat → Node → Node → OracleComp HashSpec (BitVec 256)) (height : Nat) :
    ∀ fuel level cache, level + fuel ≤ height → CorrectThrough h leaf pair height level cache →
      CorrectThrough h leaf pair height (level + fuel) (evalWithAnswerFn h (layers pair height fuel level cache)) := by
  intro fuel
  induction fuel with
  | zero => intro level cache _ hc; simpa [layers] using hc
  | succ fuel ih =>
    intro level cache hl hc
    simp only [layers, evalWithAnswerFn_bind]
    have hr := row_parent_correct h leaf pair height level cache (by omega) hc
    simpa only [Nat.add_assoc, Nat.add_comm 1 fuel] using ih (level + 1) _ (by omega) hr

theorem buildRows_correct (h : Hash) (leaf : Nat → OracleComp HashSpec (BitVec 256))
    (pair : Nat → Nat → Node → Node → OracleComp HashSpec (BitVec 256)) (height : Nat) :
    CorrectThrough h leaf pair height height (evalWithAnswerFn h (buildRows leaf pair height)) := by
  unfold buildRows
  rw [evalWithAnswerFn_bind]
  have hc : CorrectThrough h leaf pair height 0
      (evalWithAnswerFn h (row (fun i => merkleNodeOf <$> leaf i) 0 (2 ^ height) 0 (fun _ => 0))) := by
    intro k i hk hi
    have hk0 : k = 0 := by omega
    subst k
    rw [eval_row, if_pos (by simpa using hi), evalWithAnswerFn_map]
    rfl
  simpa only [Nat.zero_add] using layers_correct h leaf pair height height 0 _ (by omega) hc

end ShrincsGolfCandidate.Bgs4.TopCacheRows
