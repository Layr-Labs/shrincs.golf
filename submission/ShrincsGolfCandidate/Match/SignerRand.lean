-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.Match.BiasedJoin
import ShrincsGolfCandidate.Match.OfferCaps
import ShrincsGolfCandidate.Match.SignerModel
import ShrincsGolfCandidate.S2795.Infra

/-!
# The search with the random oracle (`SignerRand.lean`)

`search2_fail`: chance that the search finds nothing. `V_search2_le`: exponential moment of its calls. Both start from any cache that holds no call of
the tree, for any shape.
-/

namespace ShrincsGolfCandidate.S2769.Signer

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.S2769
open ShrincsGolfCandidate.S2795.Red (asked asked_bind)
open ShrincsGolfCandidate.S2795.Scheme (hQuery compBlocks compBlocks_bind)
open ShrincsGolfCandidate.S2795.Budgets
open ShrincsGolfCandidate.Match (Shp Goodn Fulln lzy Bal scan errF errG Mo pr full_fail good_fail total_moment ex_pull ex_equiv)
open ShrincsGolfCandidate.Match.Shp (Inp Orc)
open scoped ENNReal BigOperators

attribute [local irreducible] merkleNodeOf

/-! ### Cells: every input of every node -/

/-- Inputs of all nodes strictly below. -/
def Cel : Shp → Type
  | .tip _ => Empty
  | .join _ _ l r => (Cel l ⊕ Inp Node l) ⊕ (Cel r ⊕ Inp Node r)

noncomputable instance Cel.fin : ∀ s, Fintype (Cel s)
  | .tip _ => inferInstanceAs (Fintype Empty)
  | .join _ _ l r =>
    letI := Cel.fin l
    letI := Cel.fin r
    inferInstanceAs (Fintype ((Cel l ⊕ Inp Node l) ⊕ (Cel r ⊕ Inp Node r)))

/-- A function of all cells is one function per node. -/
def ce : ∀ s : Shp, (Cel s → Ans) ≃ Orc Node Ans s
  | .tip _ => ⟨fun _ => (), fun _ e => e.elim, fun f => funext fun e => e.elim, fun _ => rfl⟩
  | .join _ _ l r => (Equiv.sumArrowEquivProdArrow _ _ Ans).trans
      (((Equiv.sumArrowEquivProdArrow _ _ Ans).trans ((ce l).prodCongr (Equiv.refl _))).prodCongr
        ((Equiv.sumArrowEquivProdArrow _ _ Ans).trans ((ce r).prodCongr (Equiv.refl _))))

section
variable (c : Ctx)

/-- Call of an input of node `(k, i)`, and of a cell below it. -/
def iq : ∀ (t : Tr) (_ _ : Nat), Inp Node (shp t) → Query
  | .tip r, k, i => fun n : Fin r => c.ask k i n.1 (c.lv k i).1 (c.lv k i).2
  | .join _ _ _ _, k, i => fun p : Node × Node => c.ask k i 0 p.1 p.2
def cq : ∀ (t : Tr) (_ _ : Nat), Cel (shp t) → Query
  | .tip _, _, _ => fun e => e.elim
  | .join _ _ l r, k, i => Sum.elim (Sum.elim (cq l (k - 1) (2 * i)) (iq c l (k - 1) (2 * i))) (Sum.elim (cq r (k - 1) (2 * i + 1)) (iq c r (k - 1) (2 * i + 1)))

theorem orcT_eq (h : Hash) : ∀ (t : Tr) (k i : Nat), orcT h c t k i = (ce (shp t) fun x => h (cq c t k i x), fun x => h (iq c t k i x))
  | .tip _, _, _ => rfl
  | .join b n l r, k, i => by
    rw [orcT, orcT_eq h l, orcT_eq h r]; rfl

theorem iq_at : ∀ (t : Tr) (k i : Nat) (x : Inp Node (shp t)), ∃ n a b, At t k i k i n ∧ iq c t k i x = c.ask k i n a b
  | .tip _, _, _, x => ⟨x.1, _, _, ⟨rfl, rfl, x.2⟩, rfl⟩
  | .join .., _, _, _ => ⟨0, _, _, .inl ⟨rfl, rfl, rfl⟩, rfl⟩

theorem cq_at : ∀ (t : Tr) (k i : Nat), Fits t k → ∀ x : Cel (shp t), ∃ j i' n a b, j < k ∧ At t k i j i' n ∧ cq c t k i x = c.ask j i' n a b
  | .tip _, _, _, _, x => x.elim
  | .join b n l r, k, i, hf, x => by
    have h0 := hf.1
    rcases x with (x | x) | (x | x)
    · obtain ⟨j, i', n, a, b, g, g', e⟩ := cq_at l (k - 1) (2 * i) hf.2.1 x
      exact ⟨j, i', n, a, b, by omega, .inr (.inl g'), e⟩
    · obtain ⟨n, a, b, g', e⟩ := iq_at c l (k - 1) (2 * i) x
      exact ⟨_, _, n, a, b, by omega, .inr (.inl g'), e⟩
    · obtain ⟨j, i', n, a, b, g, g', e⟩ := cq_at r (k - 1) (2 * i + 1) hf.2.2 x
      exact ⟨j, i', n, a, b, by omega, .inr (.inr g'), e⟩
    · obtain ⟨n, a, b, g', e⟩ := iq_at c r (k - 1) (2 * i + 1) x
      exact ⟨_, _, n, a, b, by omega, .inr (.inr g'), e⟩

theorem iq_inj : ∀ (t : Tr) (k i : Nat), AskInjAt c t k i → Function.Injective (iq c t k i)
  | .tip _, _, _, hi => fun x y e => Fin.ext (hi _ _ _ _ _ _ _ _ _ _ ⟨rfl, rfl, x.2⟩ ⟨rfl, rfl, y.2⟩ e).2.2.1
  | .join .., _, _, hi => fun _ _ e => Prod.ext_iff.2 ((hi _ _ _ _ _ _ _ _ _ _ (.inl ⟨rfl, rfl, rfl⟩) (.inl ⟨rfl, rfl, rfl⟩) e).2.2.2 (.inl ⟨rfl, rfl⟩))

theorem cq_inj : ∀ (t : Tr) (k i : Nat), AskInjAt c t k i → Fits t k → Function.Injective (cq c t k i)
  | .tip _, _, _, _, _ => fun x => x.elim
  | .join b n l r, k, i, hi, hf => by
    have side : ∀ (t : Tr) (i : Nat), AskInjAt c t (k - 1) i → Fits t (k - 1) → Function.Injective (cq c t (k - 1) i) →
        Function.Injective (Sum.elim (cq c t (k - 1) i) (iq c t (k - 1) i)) := by
      intro t i hi hf hc
      refine hc.sumElim (iq_inj c t (k - 1) i hi) fun x y e => ?_
      obtain ⟨j, i', n, a, b, g, g', e1⟩ := cq_at c t (k - 1) i hf x
      obtain ⟨n', a', b', g2, e2⟩ := iq_at c t (k - 1) i y
      rw [e1, e2] at e
      have := (hi _ _ _ _ _ _ _ _ _ _ g' g2 e).1
      omega
    have ats : ∀ (t : Tr) (i : Nat), Fits t (k - 1) → ∀ x, ∃ j i' n a b, At t (k - 1) i j i' n ∧ Sum.elim (cq c t (k - 1) i) (iq c t (k - 1) i) x = c.ask j i' n a b := by
      rintro t i hf (x | x)
      · obtain ⟨j, i', n, a, b, _, g', e1⟩ := cq_at c t (k - 1) i hf x
        exact ⟨j, i', n, a, b, g', e1⟩
      · obtain ⟨n, a, b, g, e⟩ := iq_at c t (k - 1) i x
        exact ⟨_, _, n, a, b, g, e⟩
    refine (side l _ hi.left hf.2.1 (cq_inj l _ _ hi.left hf.2.1)).sumElim (side r _ hi.right hf.2.2 (cq_inj r _ _ hi.right hf.2.2)) fun x y e => ?_
    obtain ⟨j, i1, n1, a, b, g1, e1⟩ := ats l _ hf.2.1 x
    obtain ⟨j', i', n', a', b', g2, e2⟩ := ats r _ hf.2.2 y
    rw [e1, e2] at e
    obtain ⟨rfl, rfl, _⟩ := hi _ _ _ _ _ _ _ _ _ _ (.inr (.inl g1)) (.inr (.inr g2)) e
    have := (g1.anc hf.2.1).2
    have := (g2.anc hf.2.2).2
    omega

/-! ### A uniform table gives uniform functions -/

theorem bal_id : Bal (id : Ans → Ans) := fun r => by simp [Finset.filter_eq']

open Classical in
/-- Average over a uniform table. -/
theorem ev_table (Q : Finset Query) (F : (Q → Ans) → ℝ) (hF : ∀ g, 0 ≤ F g) :
    expectedValue (tableDraw Q) (fun g => ENNReal.ofReal (F g)) = ENNReal.ofReal (Finset.univ.expect F) := by
  have hp : ∀ g, Pr[= g | tableDraw Q] = (Fintype.card (Q → Ans) : ℝ≥0∞)⁻¹ := fun g => by
    unfold tableDraw
    exact @probOutput_uniformSample _ (tableSampler Q) _ g
  have h0 : (0 : ℝ) < Fintype.card (Q → Ans) := by exact_mod_cast Fintype.card_pos
  unfold expectedValue
  simp only [hp]
  rw [tsum_fintype, ← Finset.mul_sum, ← ENNReal.ofReal_sum_of_nonneg fun g _ => hF g, Fintype.expect_eq_sum_div_card, div_eq_inv_mul,
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos h0, ENNReal.ofReal_natCast]

/-- No call of the tree is cached. -/
def Fresh (t : Tr) (k : Nat) (c0 : RCache) : Prop := ∀ x, c0 (cq c t k 0 x) = none

open Classical in
/-- **The functions of the tree are uniform and independent.** -/
theorem ev_orc {t : Tr} {k : Nat} (hc : AskInjAt c t k 0) (hf : Fits t k) {c0 : RCache} (h0 : Fresh c t k c0) (Q : Finset Query)
    (hQ : ∀ x, cq c t k 0 x ∈ Q) (F : Orc Node Ans (shp t) → ℝ) (hF : ∀ o, 0 ≤ F o) :
    expectedValue (tableDraw Q) (fun g => ENNReal.ofReal (F (orcT (extend Q c0 g) c t k 0).1)) = ENNReal.ofReal (Finset.univ.expect F) := by
  rw [ev_table Q (fun g => F (orcT (extend Q c0 g) c t k 0).1) fun _ => hF _]
  congr 1
  have he : Function.Injective fun x => (⟨cq c t k 0 x, hQ x⟩ : Q) := fun x y e => cq_inj c t k 0 hc hf (Subtype.ext_iff.1 e)
  rw [← ex_equiv (ce (shp t)) F, ← ex_pull (V := Ans) id bal_id _ he fun f => F (ce (shp t) f)]
  refine Finset.expect_congr rfl fun g _ => ?_
  rw [orcT_eq]
  refine congrArg F (congrArg (ce (shp t)) (funext fun x => ?_))
  simp [extend, h0 x, hQ x]

/-! ### Failure and cost -/

theorem ev_run {α : Type} (p : OracleComp HashSpec α) (Q : Finset Query) (hQ : footprint p ⊆ Q) (c0 : RCache) (g : α → ℝ≥0∞) :
    expectedValue (roRun p c0) (fun x => g x.1) = expectedValue (tableDraw Q) fun t => g (evalWithAnswerFn (extend Q c0 t) p) := by
  have h1 : expectedValue (roRun p c0) (fun x => g x.1) = expectedValue ((simulateQ HashSpec.randomOracle p).run' c0) g := by
    rw [StateT.run'_eq, ev_map]; rfl
  have h2 : expectedValue (tableDraw Q) (fun t => g (evalWithAnswerFn (extend Q c0 t) p)) =
      expectedValue (do let t ← tableDraw Q; pure (evalWithAnswerFn (extend Q c0 t) p)) g := by
    rw [ev_bind]; simp
  rw [h1, h2]
  refine ev_congr (fun x => ?_) _
  rw [probOutput_def, probOutput_def, hashEager p Q hQ c0]

/-- Every call of the context is one block. -/
def One (c : Ctx) : Prop := ∀ k i n a b, (c.ask k i n a b).blocks = 1

theorem compBlocks_asked (h : Hash) {α : Type} (p : OracleComp HashSpec α) : compBlocks h p = ((asked h p).map Query.blocks).sum := by
  induction p using OracleComp.inductionOn with
  | pure a => rfl
  | query_bind q f ih =>
    change compBlocks h (hQuery q >>= f) = ((asked h (hQuery q >>= f)).map Query.blocks).sum
    rw [compBlocks_bind, asked_bind, List.map_append, List.sum_append]
    simp [ih]

theorem blocks_search2 (plain : Plain c) (h1 : One c) (h : Hash) (t : Tr) (k : Nat) : compBlocks h (searchM c t k) = (asked h (searchM c t k)).length := by
  rw [compBlocks_asked]
  have : ∀ q ∈ asked h (searchM c t k), q.blocks = 1 := by
    cases t with
    | tip r => intro q hq; cases hq
    | join b n tl tr =>
      obtain ⟨La, Lb, p, f1, f2, _⟩ := search2_log h c plain b n tl tr k
      intro q hq
      rcases List.mem_append.1 (p.mem_iff.1 hq) with hq | hq
      · obtain ⟨_, _, _, _, _, _, rfl⟩ := f1.at _ _ _ hq; exact h1 ..
      · obtain ⟨_, _, _, _, _, _, rfl⟩ := f2.at _ _ _ hq; exact h1 ..
  rw [List.map_congr_left this]; simp

/-- **Hard cap**, in blocks. -/
theorem blocks_search2_le (plain : Plain c) (h1 : One c) (h : Hash) (t : Tr) (k : Nat) : compBlocks h (searchM c t k) ≤ t.hard := by
  rw [blocks_search2 c plain h1]; exact search2_calls h c plain t k

open ShrincsGolfCandidate.Match (TailAt full_fail_of_tail bins)
open Match2769.Offers (valid shapes search)
open ShrincsGolfCandidate.S2769.BiasedJoin (bound short residue)

/-- The finite checks for the seven trees certify all hypotheses needed by
the modular list comparison, including the lengths after losing twins. -/
theorem valid_tail : ∀ t : Tr, valid t = true →
    0 < t.cap ∧ WFt t ∧ TailAt merkleNodeOf rsd bound (shp t)
  | .tip _, h => ⟨by simpa [valid, Tr.cap] using h, trivial, trivial⟩
  | .join b n l r, h => by
    simp only [valid, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨hp, hd, hn, he, hm, _⟩, hl⟩, hr⟩ := h
    obtain ⟨cl, wl, tl⟩ := valid_tail l hl
    obtain ⟨_, wr, tr⟩ := valid_tail r hr
    refine ⟨hn, ⟨hn, cl, he, wl, wr⟩, ?_, tl, tr⟩
    intro γ _ _ X Y h i j hi hj hin hjn
    rw [cap_shp] at hin hjn
    have e : bins b = b := by simp [bins, hp.ne']
    have bp : 0 < bins b := e.symm ▸ hp
    have eq : rsd b = residue bp := by
      funext x
      apply Fin.ext
      change x.toNat % b = x.toNat % bins b
      rw [e]
    rw [eq]
    exact short bp (by rw [e]; exact hd) X Y h hi hj (by unfold Match2769.LMAX at hm; omega)

theorem row_tail {i : Nat} (hi : i < 7) :
    WFt (search i) ∧ TailAt merkleNodeOf rsd bound (shp (search i)) :=
  (valid_tail _ (shapes i hi).1).2

open ShrincsGolfCandidate.Match (disc pT pr_disc_of_tail) in
theorem pr_disc_modular {b : Nat} (hb : 0 < b) (hd : b ∣ MERKLE_RADIX)
    (n s T : Nat) (hs : s ≤ n+n) (hm : s ≤ 2^21) :
    pr (fun h : Fin n ⊕ Fin n → Ans =>
      (disc (agree b) (List.ofFn fun i => merkleNodeOf (h (Sum.inl i)))
        (List.ofFn fun i => merkleNodeOf (h (Sum.inr i))) s).length < T) ≤
      bound * pT (Fin b) ((s+1)/2) (s/2) T := by
  have he : agree b = ShrincsGolfCandidate.Match.eqr (residue hb) := by
    funext x y
    rw [Bool.eq_iff_iff]
    simp [agree, ShrincsGolfCandidate.Match.eqr, residue]
  rw [he]
  exact pr_disc_of_tail _ _ _ _ _ hs bound
    (fun I J h hi hj => short hb hd I J h hi hj (by omega))

open Classical in
/-- **Failure per tree**, from any cache without calls of the tree. -/
theorem search2_fail_of_tail (plain : Plain c) {t : Tr} {k : Nat} (ht : 0 < t.hard) (hc : AskInjAt c t k 0) (hf : Fits t k) (hw : WFt t) (ρ : ℝ) (hρ : 1 ≤ ρ) (hb : TailAt merkleNodeOf rsd ρ (shp t)) {c0 : RCache} (h0 : Fresh c t k c0) :
    Pr[fun x => x.1 = none | roRun (searchM c t k) c0] ≤ ENNReal.ofReal (ρ * errF (1 / 2 ^ 126) (shp t)) := by
  cases t with
  | tip r => exact absurd ht (lt_irrefl _)
  | join b n tl tr =>
    set t := Tr.join b n tl tr with hT
    set Q := footprint (searchM c t k) ∪ Finset.univ.image (cq c t k 0)
    have e1 : Pr[fun x => x.1 = none | roRun (searchM c t k) c0] = expectedValue (roRun (searchM c t k) c0) (fun x => if x.1 = none then 1 else 0) := by
      rw [probEvent_eq_tsum_ite]; unfold expectedValue
      exact tsum_congr fun x => by by_cases hx : x.1 = none <;> simp only [hx, if_true, if_false, mul_one, mul_zero]
    rw [e1, ev_run (searchM c t k) Q Finset.subset_union_left c0 fun r => if r = none then 1 else 0]
    refine le_trans (expectedValue_mono _ fun g => ?_) ((ev_orc c hc hf h0 Q (fun x => Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ x)))
      (fun o => if ¬ Fulln (scan merkleNodeOf rsd) (shp t) o then (1 : ℝ) else 0) fun o => by split_ifs <;> norm_num).le.trans
      (ENNReal.ofReal_le_ofReal ((le_of_eq (Finset.expect_congr rfl fun o _ => by congr)).trans (full_fail_of_tail (scan merkleNodeOf rsd) (1 / 2 ^ 126) share_merkle ρ hρ (shp t) hw.shp hb))))
    by_cases e : evalWithAnswerFn (extend Q c0 g) (searchM c t k) = none
    · rw [if_pos e, if_pos (search2_full _ c plain b n tl tr k hw.1 e)]; simp
    · rw [if_neg e]; exact bot_le

theorem search2_fail (plain : Plain c) {t : Tr} {k : Nat} (ht : 0 < t.hard)
    (hc : AskInjAt c t k 0) (hf : Fits t k) (hw : WFt t) (hb : Bits t)
    {c0 : RCache} (h0 : Fresh c t k c0) :
    Pr[fun x => x.1 = none | roRun (searchM c t k) c0] ≤ ENNReal.ofReal (errF (1 / 2 ^ 126) (shp t)) := by
  simpa only [one_mul] using search2_fail_of_tail c plain ht hc hf hw 1 le_rfl hb.bal.tail h0

theorem search2_fail_modular (plain : Plain c) {t : Tr} {k : Nat} (ht : 0 < t.hard)
    (hc : AskInjAt c t k 0) (hf : Fits t k) (hv : valid t = true)
    {c0 : RCache} (h0 : Fresh c t k c0) :
    Pr[fun x => x.1 = none | roRun (searchM c t k) c0] ≤
      ENNReal.ofReal (bound * errF (1 / 2 ^ 126) (shp t)) :=
  search2_fail_of_tail c plain ht hc hf (valid_tail _ hv).2.1 bound (by norm_num [bound])
    (valid_tail _ hv).2.2 h0

open Classical in
/-- **Moment of the calls**, from any cache without calls of the tree. -/
theorem V_search2_le (plain : Plain c) {t : Tr} {k : Nat} (ht : 0 < t.hard) (hc : AskInjAt c t k 0) (hf : Fits t k) (hw : WFt t) (hb : Bits t) (h1 : One c) {c0 : RCache}
    (h0 : Fresh c t k c0) (z : ℝ) (hz : 1 ≤ z) :
    V (ENNReal.ofReal z) (searchM c t k) c0 ≤ ENNReal.ofReal (Mo merkleNodeOf rsd z (shp t) 1 + errG (1 / 2 ^ 126) (shp t) * z ^ t.hard) := by
  cases t with
  | tip r => exact absurd ht (lt_irrefl _)
  | join b n tl tr =>
    set t := Tr.join b n tl tr with hT
    have z0 : 0 ≤ z := by linarith
    set Q := footprint (countBlocks (searchM c t k)) ∪ Finset.univ.image (cq c t k 0)
    -- calls, as a function of the tree's functions
    set N : Orc Node Ans (shp t) → ℕ := fun o => if Goodn merkleNodeOf rsd (shp t) o then min (lzy merkleNodeOf rsd (shp t) 1 o) t.hard else t.hard
    have hN : ∀ h : Hash, compBlocks h (searchM c t k) ≤ N (orcT h c t k 0).1 := fun h => by
      have cap := blocks_search2_le c plain h1 h t k
      simp only [N]
      split_ifs with hg
      · refine le_min ?_ cap
        rw [blocks_search2 c plain h1]
        exact (search2_lazy h c plain b n tl tr k hw hg).le
      · exact cap
    unfold V
    rw [ev_run (countBlocks (searchM c t k)) Q Finset.subset_union_left c0 fun r => ENNReal.ofReal z ^ r.2]
    refine le_trans (expectedValue_mono _ fun g => ?_) ((ev_orc c hc hf h0 Q (fun x => Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ x)))
      (fun o => z ^ N o) fun o => by positivity).le.trans (ENNReal.ofReal_le_ofReal ?_))
    · rw [evalWithAnswerFn_countBlocks, ← ENNReal.ofReal_pow z0]
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_right₀ hz (hN _))
    · refine (total_moment merkleNodeOf rsd z hz (shp t) t.hard N (fun o ho => ?_) fun o => ?_).trans (add_le_add_right (mul_le_mul_of_nonneg_right
        (good_fail merkleNodeOf rsd (1 / 2 ^ 126) share_merkle (shp t) hw.shp hb.bal) (by positivity)) _)
      · simp only [N, if_pos ho]; exact min_le_left _ _
      · simp only [N]; split_ifs; exacts [min_le_right _ _, le_rfl]

end
end ShrincsGolfCandidate.S2769.Signer
