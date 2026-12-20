-- Modified 2026-12-16 by PiHiker from matejbester PR 974, commit 92c84d219cf3. Standard kernel checks enabled.
import ShrincsGolfCandidate.Match.BudCode
import ShrincsGolfCandidate.Match.BudGen
import ShrincsGolfCandidate.Match.UnsentBudCost
import ShrincsGolfCandidate.Match.UnsentBudFail
import ShrincsGolfCandidate.Match.NumMoment
import ShrincsGolfCandidate.S2795.BudVSearch

/-! # Interfaces for the top tree and the stopped offers. -/

namespace ShrincsGolfCandidate.S2769.BudU

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Bud
open ShrincsGolfCandidate.S2795.Scheme (hQuery seqM searchSkipM compBlocks compBlocks_pure compBlocks_hQuery compBlocks_bind)
open ShrincsGolfCandidate.S2795.Red (asked)
open ShrincsGolfCandidate.S2795.Wire
open ShrincsGolfCandidate.S2795.Budgets (OnlyQueries onlyQueries_pure onlyQueries_hQuery onlyQueries_bind onlyQueries_mono V V_pure V_bind_le V_of_compBlocks_le RCache roRun
  roRun_preserves_fresh zSign one_le_zSign footprint tableDraw extend)
open ShrincsGolfCandidate.S2795.Budgets.SignV (qE qE_mono qE_mul qE_add qE_pow qE_one qE_nat qE_div zSign_le one_sub_pow_le pr_unif two256)
open ShrincsGolfCandidate.S2795.Sheet (FS slot ZR)
open Match2769 (tree npos Z Z1 Z3 acc)
open scoped BigOperators ENNReal

/-! ### Answers -/

/-- Share of message answers that the signer takes. -/
def hit (l : Nat) : ℚ := (K_HIT_144 * N_SKIP l : Nat) / 2 ^ 144
theorem accU_iff (l t : Nat) (u : BitVec 256) : accU (skipOK l) l t u = true ↔ ∃ v, decodeHWotsTarget l t u = some v ∧ skipOK l v = true := by
  change Option.any _ _ = true ↔ _; rw [Option.any_eq_true]
/-- **Cost of a first search**: no call of the tree is known, and `E[z^calls] ≤ z^x`. -/
def SearchCostS {β : Type} (S : Ctx → Tr → Nat → OracleComp HashSpec β) (z : ℝ≥0∞) (c : Ctx) (t : Tr) (k x : Nat) : Prop :=
  ∀ ch : RCache, (∀ k' i n a b, ch (c.ask k' i n a b) = none) → V z (S c t k) ch ≤ z ^ x

theorem asked_only {α : Type} {P : Query → Prop} (h : Hash) (p : OracleComp HashSpec α) : OnlyQueries P p → ∀ q ∈ asked h p, P q := by
  induction p using OracleComp.inductionOn with
  | pure a => exact fun _ q hq => absurd hq List.not_mem_nil
  | query_bind q k ih =>
    intro hp r hr
    obtain ⟨h1, h2⟩ : P q ∧ ∀ u, OnlyQueries P (k u) := hp
    rcases List.mem_cons.1 (show r ∈ q :: asked h (k (h q)) from hr) with rfl | hr
    exacts [h1, ih (h q) (h2 _) r hr]

/-- Only the top tree runs this search, with a plain finisher. -/
structure LinkS (S : SearchFn) : Prop where
  only : ∀ {P : Query → Prop} {c : Ctx}, (∀ k i n a b, P (c.ask k i n a b)) →
    (∀ k i a, OnlyQueries P (c.finish k i a)) → ∀ t k, OnlyQueries P (S c t k)

def OwnU (U : WordFn) : Prop :=
  ∀ {P : Query → Prop} {c : Ctx}, (∀ k i n a b, P (c.ask k i n a b)) →
    (∀ k i a, OnlyQueries P (c.finish k i a)) → ∀ A t k, OnlyQueries P (U c A t k)

theorem own_again {U : WordFn} (hu : ProgU U) : OwnU (againU U) := by
  intro P c hc hf A t k
  refine onlyQueries_bind (hu.only hc hf A t k) fun o => ?_
  rcases o with _ | ⟨q,a⟩
  · exact onlyQueries_pure _ _
  · exact onlyQueries_bind ((onlyQueries_hQuery _ _).mpr (hc ..)) fun _ => onlyQueries_pure _ _

end ShrincsGolfCandidate.S2769.BudU
