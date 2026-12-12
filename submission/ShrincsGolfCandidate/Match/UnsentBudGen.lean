import ShrincsGolfCandidate.Match.BudGen
import ShrincsGolfCandidate.Match.UnsentBudCost
import ShrincsGolfCandidate.Match.UnsentBudFail
import ShrincsGolfCandidate.Match.NumMoment
import ShrincsGolfCandidate.S2795.BudVSearch

/-!
# Signing with unsent counters: what the budget assumes (`UnsentBudGen.lean`)

**2,762 model**, except `signAttemptS_flat` (the signer of 2,760); the budget of 2,760 is `UnsentBud60Gen.lean` and the files above it.
The signer is `Bud.signIdealS S U` (`BudGen.lean`): `S` searches the top tree and the few-time tops, `U` trees 0 to 2, joint with the message calls of the leaf above, and returns the answer
of the accepted pair. With `searchM` and `askU fullU` it is the scheme. **All hypotheses are here**: `Nums` holds the numbers of the cost tables, `Tables` what the tables prove, `SearchCosts`
what the signer needs of `S` and `U` (`costs_of`: from `Tables`, `LinkS` and `LinkU`), and `Sheet` the arithmetic of the signing moment.
-/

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
theorem hit_nn (l : Nat) : 0 ≤ hit l := by unfold hit; positivity
theorem hit_le {l : Nat} (hl : l < 4) : hit l ≤ 1 := by revert l; decide +kernel

theorem pr_good {l t : Nat} (hl : l < 4) (ht : t < htCarryT l) :
    Pr[fun u => ∃ v, decodeHWotsTarget l t u = some v ∧ skipOK l v = true | ($ᵗ BitVec 256 : ProbComp (BitVec 256))] = qE (hit l) := by
  classical
  rw [pr_unif, card_target hl ht (fun v => skipOK l v = true), ranks_skip hl, two256, hit]
  have h := qE_div (K_HIT_144 * N_SKIP l) (b := 2 ^ 144) (by positivity)
  simp only [Nat.cast_pow, Nat.cast_ofNat] at h
  exact h.symm

theorem pr_miss {l t : Nat} (hl : l < 4) (ht : t < htCarryT l) :
    Pr[fun u => ¬ ∃ v, decodeHWotsTarget l t u = some v ∧ skipOK l v = true | ($ᵗ BitVec 256 : ProbComp (BitVec 256))] = qE (1 - hit l) := by
  classical
  rw [ShrincsGolfCandidate.S2795.Budgets.probEvent_not_uniform, pr_good hl ht]
  refine (ENNReal.eq_sub_of_add_eq (by unfold qE; exact ENNReal.ofReal_ne_top) ?_).symm
  rw [← qE_add (sub_nonneg.mpr (hit_le hl)) (hit_nn l), sub_add_cancel, qE_one]

theorem accU_iff (l t : Nat) (u : BitVec 256) : accU (skipOK l) l t u = true ↔ ∃ v, decodeHWotsTarget l t u = some v ∧ skipOK l v = true := by
  change Option.any _ _ = true ↔ _; rw [Option.any_eq_true]
theorem rho_hit {l t : Nat} (hl : l < 4) (ht : t < htCarryT l) : Red.Leak.rho (accU (skipOK l) l t) = qE (1 - hit l) := by
  rw [← pr_miss hl ht, Red.Leak.rho]
  refine probEvent_ext fun u _ => ?_
  rw [← accU_iff, Bool.not_eq_true]

/-! ### Hypotheses -/

/-- Numbers of the cost tables. `X`, `XK`, `F s`: calls of a first search of the top tree (signing and keygen rate) and of a few-time top with `2^(4+s)` owners, beyond one call per
node. `Y l`: the same for the joint search of tree `l`, with its message calls. `φ l`: chance that it finds nothing. -/
structure Nums where
  X : Nat
  XK : Nat
  F : Nat → Nat
  Y : Nat → Nat
  φ : Nat → ℚ

/-- Hard cap of the joint search in tree `l`, below `TIMES`: `times_ok`. -/
def capU (l : Nat) : Nat := mTop l + (htShape l).hard
theorem capU_le : ∀ l < 3, capU l ≤ Red.TIMES := Red.Leak.times_ok

/-- **Cost of a first search**: no call of the tree is known, and `E[z^calls] ≤ z^x`. -/
def SearchCostS {β : Type} (S : Ctx → Tr → Nat → OracleComp HashSpec β) (z : ℝ≥0∞) (c : Ctx) (t : Tr) (k x : Nat) : Prop :=
  ∀ ch : RCache, (∀ k' i n a b, ch (c.ask k' i n a b) = none) → V z (S c t k) ch ≤ z ^ x

/-- Moments of the searches of the signer. -/
structure Tables (S : SearchFn) (U : WordFn) (N : Nums) : Prop where
  top : ∀ tips, SearchCostS S zSign (htCtx 3 0 tips) (htShape 3) (htHeight 3) ((2 * htN 3 - 2) + N.X)
  fts : ∀ s < 3, ∀ pos < 2 ^ 40, ∀ tops, SearchCostS S zSign (ftsCtx pos tops) (ftsShape (4 + s)) (4 + s) ((2 * 2 ^ (4 + s) - 2) + N.F s)
  joint : ∀ l < 3, ∀ p tips, ∀ cr < htCarryT (l + 1),
    SearchCostS (fun c => U c (accU (skipOK (l + 1)) (l + 1) cr)) zSign (upOf p l tips) (htShape l) (htHeight l) ((2 * htN l - 2) + N.Y l + 1)

/-- Everything that the signer needs of its searches: moments, own calls only, hard caps, failure. -/
structure SearchCosts (S : SearchFn) (U : WordFn) (N : Nums) : Prop extends Tables S U N where
  only : ∀ {P : Query → Prop} {c : Ctx}, (∀ k i n a b, P (c.ask k i n a b)) → ∀ t k, OnlyQueries P (S c t k)
  onlyU : ∀ {P : Query → Prop} {c : Ctx}, (∀ k i n a b, P (c.ask k i n a b)) → ∀ A t k, OnlyQueries P (U c A t k)
  hard : ∀ h, ∀ s < 3, ∀ pos tops, compBlocks h (S (ftsCtx pos tops) (ftsShape (4 + s)) (4 + s)) ≤ (ftsShape (4 + s)).hard
  hardU : ∀ h, ∀ l < 3, ∀ p tips A, compBlocks h (U (upOf p l tips) A (htShape l) (htHeight l)) ≤ capU l + 1
  fail : ∀ l < 3, ∀ p tips, ∀ cr < htCarryT (l + 1), ∀ ch : RCache, (∀ k i n a b, ch ((upOf p l tips).ask k i n a b) = none) →
    Pr[fun x => x.1 = none | roRun (U (upOf p l tips) (accU (skipOK (l + 1)) (l + 1) cr) (htShape l) (htHeight l)) ch] ≤ qE (N.φ l)

/-- Own calls only, read on one hash. -/
theorem asked_only {α : Type} {P : Query → Prop} (h : Hash) (p : OracleComp HashSpec α) : OnlyQueries P p → ∀ q ∈ asked h p, P q := by
  induction p using OracleComp.inductionOn with
  | pure a => exact fun _ q hq => absurd hq List.not_mem_nil
  | query_bind q k ih =>
    intro hp r hr
    obtain ⟨h1, h2⟩ : P q ∧ ∀ u, OnlyQueries P (k u) := hp
    rcases List.mem_cons.1 (show r ∈ q :: asked h (k (h q)) from hr) with rfl | hr
    exacts [h1, ih (h q) (h2 _) r hr]

theorem one_up (p : HTPos) (l : Nat) (tips : List (List Node)) : One (upOf p l tips) := fun k i n a b => by
  change Query.blocks (if k = htHeight l then _ else _) = 1
  split_ifs
  · exact blocks_wireHWots _ _ _ _ _ _
  · exact one_ht l _ tips k i n a b

/-- The joint search of the signer has the hard cap. -/
theorem full_hard (h : Hash) {l : Nat} (hl : l < 3) (p : HTPos) (tips : List (List Node)) (A : Judge) : compBlocks h (fullU (upOf p l tips) A (htShape l) (htHeight l)) ≤ capU l := by
  have e : compBlocks h (fullU (upOf p l tips) A (htShape l) (htHeight l)) = (asked h (fullU (upOf p l tips) A (htShape l) (htHeight l))).length := by
    rw [Signer.compBlocks_asked, List.map_congr_left (g := fun _ => 1) (asked_only h _ (only_full (P := fun q => q.blocks = 1) (one_up p l tips) A _ _))]
    simp
  rw [e, capU]
  obtain ⟨b, tl, tr, hj⟩ := Red.Leak.shape_eq l hl
  rw [hj]
  exact Signer.fullU_calls h _ A b (mTop l) tl tr _

/-- **What a joint search must satisfy** to replace `fullU`, in the trees of the signer: the result of `fullU` with the answer of the accepted pair, only calls of its context, the hard cap. -/
structure LinkU (U : WordFn) : Prop where
  same : ∀ h, ∀ l < 3, ∀ p tips A, evalWithAnswerFn h (U (upOf p l tips) A (htShape l) (htHeight l)) = evalWithAnswerFn h (askU fullU (upOf p l tips) A (htShape l) (htHeight l))
  only : ∀ {P : Query → Prop} {c : Ctx}, (∀ k i n a b, P (c.ask k i n a b)) → ∀ A t k, OnlyQueries P (U c A t k)
  hard : ∀ h, ∀ l < 3, ∀ p tips A, compBlocks h (U (upOf p l tips) A (htShape l) (htHeight l)) ≤ capU l + 1

/-- What a search must satisfy to replace `searchM`: only calls of its context, the hard cap. -/
structure LinkS (S : SearchFn) : Prop where
  only : ∀ {P : Query → Prop} {c : Ctx}, (∀ k i n a b, P (c.ask k i n a b)) → ∀ t k, OnlyQueries P (S c t k)
  hard : ∀ h, ∀ s < 3, ∀ pos tops, compBlocks h (S (ftsCtx pos tops) (ftsShape (4 + s)) (4 + s)) ≤ (ftsShape (4 + s)).hard

theorem link_searchM : LinkS searchM := ⟨only_search, fun h _ _ _ _ => cost_search h (one_fts _ _) _ _⟩

theorem none_ask (h : Hash) (c : Ctx) (A : Judge) (t : Tr) (k : Nat) : evalWithAnswerFn h (askU fullU c A t k) = none ↔ evalWithAnswerFn h (fullU c A t k) = none := by
  unfold askU
  rw [evalWithAnswerFn_bind]
  cases evalWithAnswerFn h (fullU c A t k) with
  | none => simp
  | some q => simp

theorem link_askU : LinkU (askU fullU) where
  same _ _ _ _ _ _ := rfl
  only hc A t k := onlyQueries_bind (only_full hc A t k) fun o => by
    cases o with
    | none => exact onlyQueries_pure _ _
    | some q => exact onlyQueries_bind ((onlyQueries_hQuery _ _).mpr (hc ..)) fun _ => onlyQueries_pure _ _
  hard h l hl p tips A := by
    unfold askU
    rw [compBlocks_bind]
    refine Nat.add_le_add (full_hard h hl p tips A) ?_
    cases evalWithAnswerFn h (fullU (upOf p l tips) A (htShape l) (htHeight l)) with
    | none => exact Nat.zero_le _
    | some q =>
      dsimp only
      rw [compBlocks_bind, compBlocks_hQuery, compBlocks_pure]
      exact (one_up p l tips ..).le

/-- Programs that fail on the same hashes fail with the same chance, from any cache. -/
theorem none_congr {β β' : Type} {p : OracleComp HashSpec (Option β)} {p' : OracleComp HashSpec (Option β')} (e : ∀ h, evalWithAnswerFn h p = none ↔ evalWithAnswerFn h p' = none) (c : RCache) :
    Pr[fun x => x.1 = none | roRun p c] = Pr[fun x => x.1 = none | roRun p' c] := by
  classical
  have key : ∀ {β : Type} (p : OracleComp HashSpec (Option β)) (Q : Finset Query), footprint p ⊆ Q →
      Pr[fun x => x.1 = none | roRun p c] = expectedValue (tableDraw Q) fun t => if evalWithAnswerFn (extend Q c t) p = none then 1 else 0 := fun p Q hQ => by
    rw [← Signer.ev_run p Q hQ c fun r => if r = none then 1 else 0, probEvent_eq_tsum_ite]
    unfold expectedValue
    exact tsum_congr fun x => by by_cases hx : x.1 = none <;> simp only [hx, if_true, if_false, mul_one, mul_zero]
  rw [key p (footprint p ∪ footprint p') Finset.subset_union_left, key p' (footprint p ∪ footprint p') Finset.subset_union_right]
  simp only [e]

/-- **The moments are enough.** `hφ` is arithmetic: short lists, twins or 14 refused words (`Signer.eU`), or `mTop l` rejected pairs. -/
theorem costs_of {N : Nums} {S : SearchFn} {U : WordFn} (hS : LinkS S) (hU : LinkU U) (T : Tables S U N)
    (hφ : ∀ l < 3, ENNReal.ofReal (Signer.eU l) + qE (1 - hit (l + 1)) ^ mTop l ≤ qE (N.φ l)) : SearchCosts S U N where
  toTables := T
  only := hS.only
  onlyU := hU.only
  hard := hS.hard
  hardU := hU.hard
  fail l hl p tips cr hcr ch h0 := by
    have := none_le p hl tips hcr h0 fun h => asked_only h _ (only_full h0 _ _ _)
    rw [rho_hit (by omega) hcr] at this
    rw [none_congr (p' := fullU (upOf p l tips) (accU (skipOK (l + 1)) (l + 1) cr) (htShape l) (htHeight l)) (fun h => by rw [hU.same h l hl]; exact none_ask h _ _ _ _) ch]
    exact this.trans (hφ l hl)

end ShrincsGolfCandidate.S2769.BudU
