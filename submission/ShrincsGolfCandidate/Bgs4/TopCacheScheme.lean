import ShrincsGolfCandidate.Bgs4.TopCacheSchemeBasic

namespace ShrincsGolfCandidate.Bgs4.TopCacheScheme

open ShrincsGolf OracleComp OracleSpec ShrincsGolfCandidate.Bgs4
open Scheme Wire

set_option Elab.async false

irreducible_def buildTopM (seed : BitVec 128) : OracleComp HashSpec TopCache.Table :=
  buildCacheM seed 3 0 9 9 0


theorem eval_buildTopM_lookup (oracle : Hash) (seed : BitVec 128)
    (level index : Nat) (hl : level ≤ 9) (hi : index < 2 ^ (9 - level)) :
    evalWithAnswerFn oracle (buildTopM seed) (level, index) =
      merkleNodeOf (evalWithAnswerFn oracle (treehashM seed 3 0 none none level index)).1 := by
  rw [buildTopM_def]
  exact eval_buildCacheM_lookup oracle seed 3 0 9 9 0 level index ⟨hl, Nat.div_eq_of_lt hi⟩


theorem compBlocks_buildTopM (oracle : Hash) (seed : BitVec 128) :
    compBlocks oracle (buildTopM seed) = KEYGEN_PAD_BLOCKS := by
  rw [buildTopM_def, compBlocks_buildCacheM,
    compBlocks_treehashM oracle seed 3 0 none none (by trivial)]
  rfl


/-- All nodes of the one top tree, in the same reduced representation as the wire. -/
def Correct (oracle : Hash) (seed : BitVec 128) (cache : TopCache.Table) : Prop :=
  ∀ level index, level ≤ 9 → index < 2 ^ (9 - level) →
    cache (level, index) =
      merkleNodeOf (evalWithAnswerFn oracle (treehashM seed 3 0 none none level index)).1

theorem buildTop_correct (oracle : Hash) (seed : BitVec 128) :
    Correct oracle seed (evalWithAnswerFn oracle (buildTopM seed)) :=
  eval_buildTopM_lookup oracle seed


theorem eval_treehashSkipM_cached (oracle : Hash) (seed : BitVec 128) (cache : TopCache.Table)
    (hc : Correct oracle seed cache) (leaf : Nat) (hl : leaf < 512) (vf : Nat → Nat) :
    ∀ h base, h ≤ 9 → leaf / 2 ^ h = base →
      evalWithAnswerFn oracle (treehashSkipM seed 3 0 leaf vf h base) =
        (TopCache.authAt cache h leaf, evalWithAnswerFn oracle (leafSkipM seed 3 0 leaf vf)) := by
  intro h
  induction h with
  | zero =>
    intro base _ hb
    have he : leaf = base := by simpa using hb
    subst base
    simp only [treehashSkipM, TopCache.authAt_zero, evalWithAnswerFn_bind, evalWithAnswerFn_pure, pow_zero, Nat.div_one]
  | succ h ih =>
    intro base hh hb
    have hq : leaf / 2 ^ h / 2 = base := by
      rwa [pow_succ, ← Nat.div_div_eq_div_mul] at hb
    have hsib := TopCache.sibling_div_pow_lt (h := 9) (by exact hl) (show h < 9 by omega)
    unfold treehashSkipM
    by_cases hleft : leaf / 2 ^ h = 2 * base
    · rw [if_pos hleft]
      simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure]
      rw [ih (2 * base) (by omega) hleft, TopCache.authAt_succ]
      have he : TopCache.sibling (leaf / 2 ^ h) = 2 * base + 1 := by
        simp [TopCache.sibling, hleft]
      rw [he, hc h (2 * base + 1) (by omega) (by rwa [he] at hsib)]
    · have hright : leaf / 2 ^ h = 2 * base + 1 := by omega
      rw [if_neg hleft]
      simp only [evalWithAnswerFn_bind, evalWithAnswerFn_pure]
      rw [ih (2 * base + 1) (by omega) hright, TopCache.authAt_succ]
      have he : TopCache.sibling (leaf / 2 ^ h) = 2 * base := by
        simp [TopCache.sibling, hright]
      rw [he, hc h (2 * base) (by omega) (by rwa [he] at hsib)]


def cachedLayerM (seed : BitVec 128) (cache : TopCache.Table) (leaf : Nat) (vf : Nat → Nat) :
    OracleComp HashSpec ((Node × Node) × List Node × List Node) := do
  let saved ← leafSkipM seed 3 0 leaf vf
  pure ((0, 0), TopCache.auth cache leaf, saved)

theorem eval_cachedLayerM (oracle : Hash) (seed : BitVec 128) (cache : TopCache.Table)
    (hc : Correct oracle seed cache) (leaf : Nat) (hl : leaf < 512) (vf : Nat → Nat) :
    evalWithAnswerFn oracle (cachedLayerM seed cache leaf vf) =
      evalWithAnswerFn oracle (htLayerSignM seed 3 0 leaf vf) := by
  unfold cachedLayerM htLayerSignM
  simp only [htMerged, show decide (3 < 3) = false by decide, Bool.false_eq_true, if_false, htHeight,
    evalWithAnswerFn_bind, evalWithAnswerFn_pure]
  rw [eval_treehashSkipM_cached oracle seed cache hc leaf hl vf 9 0 le_rfl (Nat.div_eq_of_lt hl)]
  rfl


end ShrincsGolfCandidate.Bgs4.TopCacheScheme
