import ShrincsGolfCandidate.Match.BudGen
import ShrincsGolfCandidate.Match.UnsentBudCost
import ShrincsGolfCandidate.Match.UnsentBudFail
import ShrincsGolfCandidate.Match.NumMoment
import ShrincsGolfCandidate.S2795.BudVSearch

/-!
# Signing with unsent counters: what the budget assumes (`UnsentBudGen.lean`)

The signer is `Bud.signIdealS S U UF` (`BudGen.lean`): `S` searches the top tree, `U` trees 0 to 2 and `UF` the few-time top, each joint with the message calls of the leaf above
(layer 0 for the few-time top), and returns the answer of the accepted pair. With `searchM`, `askU fullU` and `askU fullU` it is the scheme. **All hypotheses are here**: `Nums` holds the
numbers of the cost tables, `Tables` what the tables prove, `SearchCosts` what the signer needs of `S`, `U` and `UF` (`costs_of`: from `Tables`, `LinkS` and `LinkU`), and `Sheet` the
arithmetic of the signing moment.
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

/-- Numbers of the cost tables. `X`, `XK`: calls of a first search of the top tree (signing and keygen rate), beyond one call per node. `F s`: the same for the joint search of a
few-time top with `2^(4+s)` owners, with the message calls of leaf 0; `ψ` chance that it finds nothing. `Y l`: the same for the joint search of tree `l`; `φ l` chance that it finds
nothing. -/
structure Nums where
  X : Nat
  XK : Nat
  F : Nat → Nat
  Y : Nat → Nat
  φ : Nat → ℚ
  ψ : ℚ

/-- Hard cap of the joint search in tree `l`, below `TIMES`: `times_ok`. -/
def capU (l : Nat) : Nat := mTop l + (htShape l).hard
theorem capU_le : ∀ l < 3, capU l ≤ Red.TIMES := Red.Leak.times_ok

/-- Hard cap of the joint search of a few-time top with `2^(4+s)` owners. -/
def capF (s : Nat) : Nat := mTop 4 + (ftsShape (4 + s)).hard

/-- **Cost of a first search**: no call of the tree is known, and `E[z^calls] ≤ z^x`. -/
def SearchCostS {β : Type} (S : Ctx → Tr → Nat → OracleComp HashSpec β) (z : ℝ≥0∞) (c : Ctx) (t : Tr) (k x : Nat) : Prop :=
  ∀ ch : RCache, (∀ k' i n a b, ch (c.ask k' i n a b) = none) → V z (S c t k) ch ≤ z ^ x

/-- Moments of the searches of the signer. -/
structure Tables (S : SearchFn) (U UF : WordFn) (N : Nums) : Prop where
  top : ∀ nds, SearchCostS S zSign (htCtx 3 0 nds) (htShape 3) (htHeight 3) ((htN 3 - 2) + N.X)
  fts : ∀ p : HTPos, ∀ tops, ∀ cr < htCarryT 0,
    SearchCostS (fun c => UF c (accU (skipOK 0) 0 cr)) zSign (ftsUp p tops) (ftsShape p.uLog) p.uLog ((2 * 2 ^ p.uLog - 2) + N.F p.sh)
  joint : ∀ l < 3, ∀ p nds, ∀ cr < htCarryT (l + 1),
    SearchCostS (fun c => U c (accU (skipOK (l + 1)) (l + 1) cr)) zSign (upOf p l nds) (htShape l) (htHeight l) ((htN l - 2) + N.Y l + 1)

/-- Everything that the signer needs of its searches: moments, own calls only, hard caps, failure. -/
structure SearchCosts (S : SearchFn) (U UF : WordFn) (N : Nums) : Prop extends Tables S U UF N where
  only : ∀ {P : Query → Prop} {c : Ctx}, (∀ k i n a b, P (c.ask k i n a b)) → ∀ t k, OnlyQueries P (S c t k)
  onlyU : ∀ {P : Query → Prop} {c : Ctx}, (∀ k i n a b, P (c.ask k i n a b)) → ∀ A t k, OnlyQueries P (U c A t k)
  onlyF : ∀ {P : Query → Prop} {c : Ctx}, (∀ k i n a b, P (c.ask k i n a b)) → ∀ A t k, OnlyQueries P (UF c A t k)
  hardU : ∀ h, ∀ l < 3, ∀ p nds A, compBlocks h (U (upOf p l nds) A (htShape l) (htHeight l)) ≤ capU l + 1
  hardF : ∀ h p tops A, compBlocks h (UF (ftsUp p tops) A (ftsShape p.uLog) p.uLog) ≤ capF p.sh
  fail : ∀ l < 3, ∀ p nds, ∀ cr < htCarryT (l + 1), ∀ ch : RCache, (∀ k i n a b, ch ((upOf p l nds).ask k i n a b) = none) →
    Pr[fun x => x.1 = none | roRun (U (upOf p l nds) (accU (skipOK (l + 1)) (l + 1) cr) (htShape l) (htHeight l)) ch] ≤ qE (N.φ l)
  failF : ∀ p tops, ∀ cr < htCarryT 0, ∀ ch : RCache, (∀ k i n a b, ch ((ftsUp p tops).ask k i n a b) = none) →
    Pr[fun x => x.1 = none | roRun (UF (ftsUp p tops) (accU (skipOK 0) 0 cr) (ftsShape p.uLog) p.uLog) ch] ≤ qE N.ψ

/-- Own calls only, read on one hash. -/
theorem asked_only {α : Type} {P : Query → Prop} (h : Hash) (p : OracleComp HashSpec α) : OnlyQueries P p → ∀ q ∈ asked h p, P q := by
  induction p using OracleComp.inductionOn with
  | pure a => exact fun _ q hq => absurd hq List.not_mem_nil
  | query_bind q k ih =>
    intro hp r hr
    obtain ⟨h1, h2⟩ : P q ∧ ∀ u, OnlyQueries P (k u) := hp
    rcases List.mem_cons.1 (show r ∈ q :: asked h (k (h q)) from hr) with rfl | hr
    exacts [h1, ih (h q) (h2 _) r hr]

theorem one_up (p : HTPos) (l : Nat) (nds : List Node) : One (upOf p l nds) := fun k i n a b => by
  change Query.blocks (if k = htHeight l then _ else _) = 1
  split_ifs
  · exact blocks_wireHWots _ _ _ _ _ _
  · exact one_ht l _ nds k i n a b

theorem one_fts_up (p : HTPos) (tops : List (Node × Node)) : One (ftsUp p tops) := fun k i n a b => by
  change Query.blocks (if k = p.uLog then _ else _) = 1
  split_ifs
  · exact blocks_wireHWots _ _ _ _ _ _
  · exact one_fts p.nat tops k i n a b

/-- The joint search of the signer has the hard cap. -/
theorem full_hard (h : Hash) {l : Nat} (hl : l < 3) (p : HTPos) (nds : List Node) (A : Judge) : compBlocks h (fullU (upOf p l nds) A (htShape l) (htHeight l)) ≤ capU l := by
  have e : compBlocks h (fullU (upOf p l nds) A (htShape l) (htHeight l)) = (asked h (fullU (upOf p l nds) A (htShape l) (htHeight l))).length := by
    rw [Signer.compBlocks_asked, List.map_congr_left (g := fun _ => 1) (asked_only h _ (only_full (P := fun q => q.blocks = 1) (one_up p l nds) A _ _))]
    simp
  rw [e, capU]
  obtain ⟨b, tl, tr, hj⟩ := Red.Leak.shape_eq l hl
  rw [hj]
  exact Signer.fullU_calls h _ A b (mTop l) tl tr _

/-- The joint search of the few-time top has the hard cap. -/
theorem full_hard_fts (h : Hash) (p : HTPos) (tops : List (Node × Node)) (A : Judge) : compBlocks h (fullU (ftsUp p tops) A (ftsShape p.uLog) p.uLog) ≤ capF p.sh := by
  have e : compBlocks h (fullU (ftsUp p tops) A (ftsShape p.uLog) p.uLog) = (asked h (fullU (ftsUp p tops) A (ftsShape p.uLog) p.uLog)).length := by
    rw [Signer.compBlocks_asked, List.map_congr_left (g := fun _ => 1) (asked_only h _ (only_full (P := fun q => q.blocks = 1) (one_fts_up p tops) A _ _))]
    simp
  rw [e, show capF p.sh = mTop 4 + (ftsShape p.uLog).hard from rfl]
  obtain ⟨u4, u7⟩ := uLog_lt p
  obtain ⟨b, tl, tr, hj⟩ := fts_shape _ u7 u4
  rw [hj]
  exact Signer.fullU_calls h _ A b (mTop 4) tl tr _

/-- **What a joint search must satisfy** to replace `fullU` in the trees of the signer: the result of `fullU` with the answer of the accepted pair, only calls of its context, the
hard cap. -/
structure LinkU (U : WordFn) : Prop where
  same : ∀ h, ∀ l < 3, ∀ p nds A, evalWithAnswerFn h (U (upOf p l nds) A (htShape l) (htHeight l)) = evalWithAnswerFn h (askU fullU (upOf p l nds) A (htShape l) (htHeight l))
  only : ∀ {P : Query → Prop} {c : Ctx}, (∀ k i n a b, P (c.ask k i n a b)) → ∀ A t k, OnlyQueries P (U c A t k)
  hard : ∀ h, ∀ l < 3, ∀ p nds A, compBlocks h (U (upOf p l nds) A (htShape l) (htHeight l)) ≤ capU l + 1

/-- **What the joint search of a few-time top must satisfy**: the result of `fullU` with the answer of the accepted pair, only calls of its context, the hard cap of `fullU`
(no repeated message call). -/
structure LinkF (UF : WordFn) : Prop where
  sameF : ∀ h p tops A, evalWithAnswerFn h (UF (ftsUp p tops) A (ftsShape p.uLog) p.uLog) = evalWithAnswerFn h (askU fullU (ftsUp p tops) A (ftsShape p.uLog) p.uLog)
  onlyF : ∀ {P : Query → Prop} {c : Ctx}, (∀ k i n a b, P (c.ask k i n a b)) → ∀ A t k, OnlyQueries P (UF c A t k)
  hardF : ∀ h p tops A, compBlocks h (UF (ftsUp p tops) A (ftsShape p.uLog) p.uLog) ≤ capF p.sh

/-- What a search must satisfy to replace `searchM`: only calls of its context. -/
structure LinkS (S : SearchFn) : Prop where
  only : ∀ {P : Query → Prop} {c : Ctx}, (∀ k i n a b, P (c.ask k i n a b)) → ∀ t k, OnlyQueries P (S c t k)

theorem link_searchM : LinkS searchM := ⟨only_search⟩

theorem none_ask (h : Hash) (c : Ctx) (A : Judge) (t : Tr) (k : Nat) : evalWithAnswerFn h (askU fullU c A t k) = none ↔ evalWithAnswerFn h (fullU c A t k) = none := by
  unfold askU
  rw [evalWithAnswerFn_bind]
  cases evalWithAnswerFn h (fullU c A t k) with
  | none => simp
  | some q => simp [evalWithAnswerFn_bind]

/-- The answer call after `fullU` costs one call of the context. -/
theorem ask_hard (h : Hash) {c : Ctx} (hc : One c) (A : Judge) (t : Tr) (k C : Nat) (hf : compBlocks h (fullU c A t k) ≤ C) : compBlocks h (askU fullU c A t k) ≤ C + 1 := by
  unfold askU
  rw [compBlocks_bind]
  refine Nat.add_le_add hf ?_
  cases evalWithAnswerFn h (fullU c A t k) with
  | none => exact Nat.zero_le _
  | some q =>
    dsimp only
    rw [compBlocks_bind, compBlocks_hQuery, compBlocks_pure]
    exact (hc ..).le

theorem link_askU : LinkU (askU fullU) where
  same _ _ _ _ _ _ := rfl
  only hc A t k := onlyQueries_bind (only_full hc A t k) fun o => by
    cases o with
    | none => exact onlyQueries_pure _ _
    | some q => exact onlyQueries_bind ((onlyQueries_hQuery _ _).mpr (hc ..)) fun _ => onlyQueries_pure _ _
  hard h l hl p nds A := ask_hard h (one_up p l nds) A _ _ _ (full_hard h hl p nds A)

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

/-- **The moments are enough.** `hφ`, `hψ` are arithmetic: short lists, twins or 14 refused words (`Signer.eU`, `Signer.eF`), or `mTop` rejected pairs. -/
theorem costs_of {N : Nums} {S : SearchFn} {U UF : WordFn} (hS : LinkS S) (hU : LinkU U) (hF : LinkF UF) (T : Tables S U UF N)
    (hφ : ∀ l < 3, ENNReal.ofReal (Signer.eU l) + qE (1 - hit (l + 1)) ^ mTop l ≤ qE (N.φ l))
    (hψ : ENNReal.ofReal Signer.eF + qE (1 - hit 0) ^ mTop 4 ≤ qE N.ψ) : SearchCosts S U UF N where
  toTables := T
  only := hS.only
  onlyU := hU.only
  onlyF := hF.onlyF
  hardU := hU.hard
  hardF := hF.hardF
  fail l hl p nds cr hcr ch h0 := by
    have := none_le p hl nds hcr h0 fun h => asked_only h _ (only_full h0 _ _ _)
    rw [rho_hit (by omega) hcr] at this
    rw [none_congr (p' := fullU (upOf p l nds) (accU (skipOK (l + 1)) (l + 1) cr) (htShape l) (htHeight l)) (fun h => by rw [hU.same h l hl]; exact none_ask h _ _ _ _) ch]
    exact this.trans (hφ l hl)
  failF p tops cr hcr ch h0 := by
    have := none_fts p tops hcr h0 fun h => asked_only h _ (only_full h0 _ _ _)
    rw [rho_hit (by norm_num) hcr] at this
    rw [none_congr (p' := fullU (ftsUp p tops) (accU (skipOK 0) 0 cr) (ftsShape p.uLog) p.uLog) (fun h => by rw [hF.sameF h]; exact none_ask h _ _ _ _) ch]
    exact this.trans hψ

/-- **Arithmetic of the signing moment.** Powers of `zSign`, rounded up: `top` the top tree, `sb` the sibling leaf of layer 0, `op` the opening of layer 3. `fs s`: the few-time part
with `2^(4+s)` owners and its joint search, `fh s` the same with the hard cap. `tr l`: sibling leaf of layer `l + 1`, other leaves of tree `l`, joint search, extra call; `hd l`: the same
with the hard cap. `k 0 + k 1 * X` bounds one attempt below a fresh leaf of layer 0 after its few-time part, with `X` after a failure; `k 2 + k 3 * X` one below an old leaf of layer 1;
`k 4`, `k 5` the mean few-time part. `u j`: potential after `j` rejected positions. -/
structure Sheet (N : Nums) where
  (top sb op : ℚ) (fs fh tr hd k u : Nat → ℚ)
  top_le : zSign ^ (tree 3 + N.X) ≤ qE top
  fs_le : ∀ s < 3, zSign ^ (FS (2 ^ (4 + s)) + 1 + (N.F s + 1)) ≤ qE (fs s)
  fh_le : ∀ s < 3, zSign ^ (FS (2 ^ (4 + s)) + 1 + (capF s + 1)) ≤ qE (fh s)
  sb_le : zSign ^ sibC 0 ≤ qE sb
  op_le : zSign ^ opC ≤ qE op
  tr_le : ∀ l < 3, zSign ^ (sibC (l + 1) + (lvsC l + ((htN l - 2) + N.Y l + 1))) ≤ qE (tr l)
  hd_le : ∀ l < 3, zSign ^ (sibC (l + 1) + (lvsC l + (capU l + 1))) ≤ qE (hd l)
  one : 1 ≤ sb ∧ 1 ≤ op ∧ 0 ≤ top ∧ 0 ≤ N.ψ
  one' : ∀ l < 3, 1 ≤ tr l ∧ 1 ≤ hd l ∧ 0 ≤ N.φ l ∧ 1 ≤ fs l ∧ 1 ≤ fh l
  fh_le2 : ∀ s < 3, fh s ≤ fh 2
  k_nn : ∀ i < 6, 0 ≤ k i
  k0 : sb * (tr 0 * (tr 1 * (tr 2 * op))) ≤ k 0
  k1 : sb * (tr 0 * (tr 1 * (hd 2 * N.φ 2) + hd 1 * N.φ 1) + hd 0 * N.φ 0) ≤ k 1
  k2 : sb * (hd 0 * (tr 1 * (tr 2 * op))) ≤ k 2
  k3 : sb * (hd 0 * (tr 1 * (hd 2 * N.φ 2) + hd 1 * N.φ 1 + 1) + 1) ≤ k 3
  k4 : (npos 0 * slot 0 : Nat) / (Z : ℚ) * fs 0 + (npos 1 * slot 1 : Nat) / (Z : ℚ) * fs 1 + (npos 2 * slot 2 : Nat) / (Z : ℚ) * fs 2 ≤ k 4
  k5 : (npos 0 * slot 0 : Nat) / (Z : ℚ) * fh 0 + (npos 1 * slot 1 : Nat) / (Z : ℚ) * fh 1 + (npos 2 * slot 2 : Nat) / (Z : ℚ) * fh 2 ≤ k 5
  u_one : ∀ j ≤ REJ_CAP + 1, 1 ≤ u j
  level : ∀ j ≤ REJ_CAP, ZR * ((1 - acc) * u j + acc * ((j * (6 / Z3) : ℚ) * u j + k 4 * (k 0 + k 1 * u (j + 1)) + k 5 * (sb * N.ψ) * u (j + 1) +
    (j * (6 / Z3) * (6 / Z1) / 512 : ℚ) * (fh 2 * (k 2 + k 3 * u (j + 1))))) ≤ u j
  moment : top * ZR * u 0 ≤ 2 ^ 16

end ShrincsGolfCandidate.S2769.BudU
