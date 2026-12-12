import ShrincsGolfCandidate.Match.UnsentLeak2
import ShrincsGolfCandidate.Match.UnsentLeakNum
import ShrincsGolfCandidate.Match.BudCode

/-!
# The searches below the leaves of layers 1 to 3 (`UnsentLeak3.lean`)
`unsent_law`: such a search fails with a chance of at most `ρ ^ mTop + eU` (`err_all`: twins, short lists, 14 refused words). `alive`: it succeeds at least half the time. `dead`: it fails with chance at least
`2 ^ -60`. An answer is accepted with chance between 1 / 57,000 and 1 / 47,000. The carry of the leaf above does not matter (`Unsent4.evalU`), so a hidden sibling leaf cannot leak here.
-/

namespace ShrincsGolfCandidate.S2769.Red.Leak

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme ShrincsGolfCandidate.S2769.Signer ShrincsGolfCandidate.S2769.Red
open ShrincsGolfCandidate.S2769.Red.Unsent4
open ShrincsGolfCandidate.S2795.Red (asked)
open ShrincsGolfCandidate.S2795.Scheme (hQuery)
open ShrincsGolfCandidate.S2769.Bud (card_target ranks_skip)
open scoped ENNReal

/-! ### No call twice, for every hash -/

theorem run_of {α : Type} (h : Hash) (p : OracleComp HashSpec α) : ∀ (i : Nat) (g : Nat → Rs), (∀ (j : Nat) (q : Query), (asked h p)[j]? = some q → g (i + j) = h q) → (runS g p i).2 = asked h p := by
  induction p using OracleComp.inductionOn with
  | pure a => exact fun _ _ _ => rfl
  | query_bind q k ih =>
    intro i g e
    have e : ∀ (j : Nat) (r : Query), (q :: asked h (k (h q)))[j]? = some r → g (i + j) = h r := e
    have e0 : g i = h q := e 0 q rfl
    change q :: (runS g (k (g i)) (i + 1)).2 = q :: asked h (k (h q))
    rw [e0, ih (h q) (i + 1) g fun j r hj => by rw [← e (j + 1) r hj]; congr 1; omega]

def v0 : CircuitVals := ⟨fun _ => 0, fun _ => 0, fun _ => 0⟩

theorem once_hash (ok : List Nat → Bool) (w : WotsLeaf) (h : Hash) : (asked h (fullU (ctxU w (ctxOf v0 w.sub)) (accU ok w.l.val 0) w.sub.shape w.sub.height)).Nodup := by
  rw [← run_of h _ 0 (fun j => h ((asked h (fullU (ctxU w (ctxOf v0 w.sub)) (accU ok w.l.val 0) w.sub.shape w.sub.height)).getD j ⟨0, 0⟩)) fun j q hj => by
    rw [Nat.zero_add, List.getD_eq_getElem?_getD, hj]; rfl]
  exact once_U ok v0 _ w

/-! ### The trees -/

theorem sub_eq (w : WotsLeaf) (h0 : w.l.val ≠ 0) : ∃ (l : Fin 4) (tree : TreeN l.val), w.l.val = l.val + 1 ∧ l.val < 3 ∧ w.sub = .ht l tree := by
  have := w.l.isLt
  exact ⟨⟨w.l.val - 1, by omega⟩, _, by simp only; omega, by simp only; omega, dif_neg h0⟩

theorem shape_eq : ∀ l < 3, ∃ b tl tr, htShape l = .join b (mTop l) tl tr := fun l hl => by
  interval_cases l <;> exact ⟨_, _, _, rfl⟩
theorem times_ok : ∀ l < 3, mTop l + (htShape l).hard ≤ TIMES := by decide +kernel

/-- Calls of the search do not collide. -/
theorem inj_up (w : WotsLeaf) {l : Fin 4} {tree : TreeN l.val} (hs : w.sub = .ht l tree) : AskInjAt (ctxU w (ctxOf v0 w.sub)) (htShape l.val) (htHeight l.val) 0 := by
  obtain ⟨a1, a2⟩ := ask_ht l.val tree.val l.isLt (tree.isLt.trans_le (Nat.pow_le_pow_right (by norm_num) ((PkI.bits_le l).trans (by norm_num)))) (tipsVals v0 l tree)
  have hh : w.sub.height = htHeight l.val := by rw [hs]; rfl
  have node : ∀ {j i n : Nat} (a b : Node), j ≠ htHeight l.val → (ctxU w (ctxOf v0 w.sub)).ask j i n a b = (htCtx l.val tree.val (tipsVals v0 l tree)).ask j i n a b := fun {j i n} a b hj => by
    change (if j = w.sub.height then _ else _) = _
    rw [if_neg (by rw [hh]; exact hj), hs]; rfl
  have root : ∀ {i n : Nat} (a b : Node), (ctxU w (ctxOf v0 w.sub)).ask (htHeight l.val) i n a b = msgQ w a b := fun a b => if_pos hh.symm
  have ne_msg : ∀ j i n a b a' b', (htCtx l.val tree.val (tipsVals v0 l tree)).ask j i n a b ≠ msgQ w a' b' := fun j i n a b a' b' => by
    cases ht : isLeafTip l.val j i with
    | true =>
      let es := (tipsVals v0 l tree).getD (leafAtIdx l.val j i) []
      have eq : (htCtx l.val tree.val (tipsVals v0 l tree)).ask j i n a b = NodeCall.q ⟨.ht l tree, j, i, n, es.getD 0 0, es.getD 1 0, es.getD 2 0⟩ := by
        simp only [htCtx, NodeCall.q, ht, ↓reduceIte, Scheme.Fold.wireFoldLeafN,
          List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; rfl
      rw [eq]; exact node_ne_msg _ w a' b'
    | false =>
      have eq : (htCtx l.val tree.val (tipsVals v0 l tree)).ask j i n a b = NodeCall.q ⟨.ht l tree, j, i, n, a, b, 0⟩ := by
        simp only [htCtx, NodeCall.q, ht, Bool.false_eq_true, ↓reduceIte]
      rw [eq]; exact node_ne_msg _ w a' b'
  have low : ∀ {t : Tr} {k i j i' n : Nat}, 0 < k → Signer.Fits t (k - 1) → At t (k - 1) i j i' n → j ≠ k := fun h0 hf g => by have := (g.anc hf).1; omega
  have top : ∀ {i n : Nat}, At (htShape l.val) (htHeight l.val) 0 (htHeight l.val) i n → i = 0 ∧ (n = 0 ∨ ∃ r, htShape l.val = .tip r) := fun {i n} g => by
    generalize htShape l.val = t at g a2
    cases t with
    | tip r => exact ⟨g.2.1, .inr ⟨r, rfl⟩⟩
    | join b m x y =>
      rcases g with g | g | g
      · exact ⟨g.2.1, .inl g.2.2⟩
      · exact absurd rfl (low a2.1 a2.2.1 g)
      · exact absurd rfl (low a2.1 a2.2.2 g)
  have notip : ∀ r, htShape l.val ≠ .tip r := fun r e => by have := (ok_ht l.val l.isLt).2.2; rw [e] at this; exact absurd this (lt_irrefl _)
  intro j j' i i' n n' a a' b b' g g' e
  by_cases hj : j = htHeight l.val <;> by_cases hj' : j' = htHeight l.val
  · subst hj; subst hj'
    rw [root, root] at e
    obtain ⟨-, e1, e2⟩ := msgQ_inj e
    obtain ⟨t1, t2 | ⟨r, t2⟩⟩ := top g
    · obtain ⟨s1, s2 | ⟨r, s2⟩⟩ := top g'
      · exact ⟨rfl, t1.trans s1.symm, t2.trans s2.symm, fun _ => ⟨e1, e2⟩⟩
      · exact absurd s2 (notip r)
    · exact absurd t2 (notip r)
  · subst hj; rw [root, node _ _ hj'] at e; exact absurd e.symm (ne_msg _ _ _ _ _ _ _)
  · subst hj'; rw [root, node _ _ hj] at e; exact absurd e (ne_msg _ _ _ _ _ _ _)
  · rw [node _ _ hj, node _ _ hj'] at e; exact a1 _ _ _ _ _ _ _ _ _ _ g g' e

open Classical in
/-- Message calls of `w`. -/
noncomputable def isMsg (w : WotsLeaf) (q : Query) : Bool := decide (∃ a b, q = msgQ w a b)

/-- Refused words: at most one answer in `48 * 80000`. -/
theorem bad_count : ∀ l < 4, N_SKIP l ≤ N_HTX l ∧ K_HIT_144 * (N_HTX l - N_SKIP l) * 2 ^ 112 * (48 * 80000) ≤ 2 ^ 256 := by decide +kernel

theorem sig_le {l cr : Nat} (hl : l < 4) (hc : cr < htCarryT l) : sig (accU (skipOK l) l cr).bad ≤ ENNReal.ofReal (1 / (48 * 80000)) := by
  classical
  have h1 := card_target hl hc fun v => ¬ skipOK l v = true
  have hn := Finset.card_filter_add_card_filter_not (s := Finset.range (N_HTX l)) fun r => skipOK l (unrankWots l r) = true
  rw [ranks_skip hl, Finset.card_range] at hn
  rw [show ((Finset.range (N_HTX l)).filter fun r => ¬ skipOK l (unrankWots l r) = true).card = N_HTX l - N_SKIP l by omega] at h1
  have e : (Finset.univ.filter fun u : Rs => (accU (skipOK l) l cr).bad u = true) = (Finset.univ.filter fun u : Rs => ∃ v, decodeHWotsTarget l cr u = some v ∧ ¬ skipOK l v = true) := by
    refine Finset.filter_congr fun u _ => ?_
    change Option.any _ _ = true ↔ _
    cases decodeHWotsTarget l cr u <;> simp
  have hc' : Fintype.card Rs = 2 ^ 256 := by simp
  have h2 := (bad_count l hl).2
  obtain ⟨y, hy⟩ : ∃ y, y = K_HIT_144 * (N_HTX l - N_SKIP l) * 2 ^ 112 := ⟨_, rfl⟩
  rw [← hy] at h1 h2
  rw [sig, probEvent_uniformSample, hc', e, h1]
  have h3 : (y : ℝ) * (48 * 80000) ≤ 2 ^ 256 := by exact_mod_cast h2
  have h4 : (y : ℝ) / (2 ^ 256 : ℕ) ≤ 1 / (48 * 80000) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, div_le_div_iff₀ (by positivity) (by positivity)]; linarith
  refine le_of_eq_of_le ?_ (ENNReal.ofReal_le_ofReal h4)
  rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]

theorem top_le : ∀ l < 3, mTop l ≤ 80000 * 17 := by decide

/-- **`SKIP_K + 1` refused words** among the offers of tree `l`. -/
theorem many_le {l cr : Nat} (hl : l < 3) (hc : cr < htCarryT (l + 1)) : many (accU (skipOK (l + 1)) (l + 1) cr) (mTop l) ≤ ENNReal.ofReal (1 / 2 ^ 53) := by
  have h1 : 1 + sig (accU (skipOK (l + 1)) (l + 1) cr).bad * 48 ≤ ENNReal.ofReal (1 + 1 / 80000) := by
    refine (add_le_add_right (mul_le_mul_left (sig_le (by omega) hc) 48) 1).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_add (by norm_num) (by positivity), ENNReal.ofReal_one, ← ENNReal.ofReal_ofNat 48, ← ENNReal.ofReal_mul (by positivity)]
    norm_num
  have h2 : ((1 : ℝ) + 1 / 80000) ^ 80000 ≤ 2.7182818286 := by
    refine (pow_le_pow_left₀ (by positivity) ((add_comm _ _).trans_le (Real.add_one_le_exp _)) _).trans ?_
    rw [← Real.exp_nat_mul, show ((80000 : ℕ) : ℝ) * (1 / 80000) = 1 by norm_num]
    exact Real.exp_one_lt_d9.le
  have h3 : ((1 : ℝ) + 1 / 80000) ^ mTop l ≤ 2.7182818286 ^ 17 :=
    (pow_le_pow_right₀ (by norm_num) (top_le l hl)).trans (by rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) h2 17)
  unfold many
  refine (ENNReal.div_le_div_right (pow_le_pow_left₀ bot_le h1 _) _).trans ?_
  rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_ofNat 48, ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_div_of_pos (by positivity)]
  refine ENNReal.ofReal_le_ofReal ((div_le_div_of_nonneg_right h3 (by positivity)).trans ?_)
  norm_num [SKIP_K]

/-- Twins, short lists and refused words together. -/
theorem err_all {l cr : Nat} (hl : l < 3) (hc : cr < htCarryT (l + 1)) (x : ℝ≥0∞) :
    ENNReal.ofReal (Match.errG (1 / 2 ^ 126) (shp (htShape l))) + (x + many (accU (skipOK (l + 1)) (l + 1) cr) (mTop l)) ≤ ENNReal.ofReal (eU l) + x := by
  refine (add_le_add (ENNReal.ofReal_le_ofReal (errG_up hl)) (add_le_add_right (many_le hl hc) x)).trans (le_of_eq_of_le ?_ (add_le_add_left (ENNReal.ofReal_le_ofReal (show wHt l + 1 / 2 ^ 85 + 1 / 2 ^ 53 ≤ eU l by unfold eU; linarith [show (1 : ℝ) / 2 ^ 85 + 1 / 2 ^ 53 ≤ 1 / 2 ^ 52 by norm_num])) x))
  rw [ENNReal.ofReal_add (add_nonneg (by unfold wHt; split <;> positivity) (by positivity)) (by positivity)]; ring

/-- Both bounds for the failure of one search. -/
theorem unsent_law (w : WotsLeaf) (h0 : w.l.val ≠ 0) :
    rho (accU (skipOK w.l.val) w.l.val 0) ^ mTop (w.l.val - 1) ≤ Pr[fun f : TimeN → Rs => pairU (skipOK w.l.val) (stream f) w = none | $ᵗ (TimeN → Rs)] ∧
    Pr[fun f : TimeN → Rs => pairU (skipOK w.l.val) (stream f) w = none | $ᵗ (TimeN → Rs)] ≤
      ENNReal.ofReal (eU (w.l.val - 1)) + rho (accU (skipOK w.l.val) w.l.val 0) ^ mTop (w.l.val - 1) := by
  obtain ⟨l, tree, hl, hl3, hs⟩ := sub_eq w h0
  obtain ⟨b, tl, tr, hj⟩ := shape_eq l.val hl3
  have hi := inj_up w hs
  obtain ⟨f1, f2, f3, _⟩ := okb_sound (ok_ht l.val l.isLt).1
  have nd := once_hash (skipOK w.l.val) w
  have hT := times_ok l.val hl3
  have e1 : w.sub.shape = htShape l.val := by rw [hs]; rfl
  have e2 : w.sub.height = htHeight l.val := by rw [hs]; rfl
  have hk : 0 < htHeight l.val := by unfold htHeight; split <;> norm_num
  have e3 : ∀ f : TimeN → Rs, pairU (skipOK w.l.val) (stream f) w =
      (runS (stream f) (fullU (ctxU w (ctxOf v0 w.sub)) (accU (skipOK w.l.val) w.l.val 0) (.join b (mTop l.val) tl tr) (htHeight l.val)) 0).1 := fun f => by
    unfold pairU; rw [e1, e2, hj]; exact (sim_full _ _ _ _ _ _ 0).1
  have hM : ∀ a b, isMsg w ((ctxU w (ctxOf v0 w.sub)).ask (htHeight l.val) 0 0 a b) = true := fun a b => by
    rw [← e2, ask_root _ 0]; exact decide_eq_true ⟨a, b, rfl⟩
  have hN : ∀ j < htHeight l.val, ∀ i n a b, isMsg w ((ctxU w (ctxOf v0 w.sub)).ask j i n a b) = false := fun j hj i n a b => by
    refine decide_eq_false fun ⟨a', b', e⟩ => ?_
    change (if j = w.sub.height then _ else _) = _ at e
    rw [if_neg (by omega), hs] at e
    cases ht : isLeafTip l.val j i with
    | true =>
      let es := (tipsVals v0 l tree).getD (leafAtIdx l.val j i) []
      have eq : (ctxOf v0 (.ht l tree)).ask j i n a b = NodeCall.q ⟨.ht l tree, j, i, n, es.getD 0 0, es.getD 1 0, es.getD 2 0⟩ := by
        simp only [ctxOf, htCtx, NodeCall.q, ht, ↓reduceIte, Scheme.Fold.wireFoldLeafN,
          List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]; rfl
      exact node_ne_msg _ w a' b' (eq.symm.trans e)
    | false =>
      have eq : (ctxOf v0 (.ht l tree)).ask j i n a b = NodeCall.q ⟨.ht l tree, j, i, n, a, b, 0⟩ := by
        simp only [ctxOf, htCtx, NodeCall.q, ht, Bool.false_eq_true, ↓reduceIte]
      exact node_ne_msg _ w a' b' (eq.symm.trans e)
  rw [e1, e2, hj] at nd
  rw [hj] at hi f1 f2 f3 hT
  simp only [e3]
  rw [show w.l.val - 1 = l.val by omega]
  refine ⟨fail_ge hk hM hN nd hT, (fail_le hk hM hN nd hT hi f1 f2 f3).trans ?_⟩
  have := err_all hl3 (by rw [← hl]; exact (PkACD.nums w.l).2.1) (rho (accU (skipOK w.l.val) w.l.val 0) ^ mTop l.val)
  rwa [← hl, hj] at this

/-! ### Numbers -/

theorem acc_count : ∀ l < 4, l ≠ 0 → K_HIT_144 * N_SKIP l * 2 ^ 112 * 45000 ≤ 2 ^ 256 ∧ 2 ^ 256 ≤ K_HIT_144 * N_SKIP l * 2 ^ 112 * 57000 := by decide +kernel

theorem rho_eq {l : Nat} (hl : l < 4) : rho (accU (skipOK l) l 0) = ENNReal.ofReal (1 - (K_HIT_144 * N_SKIP l * 2 ^ 112 : Nat) / 2 ^ 256) := by
  classical
  have h1 := card_target hl (PkACD.nums ⟨l, hl⟩).2.1 fun v => skipOK l v = true
  rw [ranks_skip hl] at h1
  have e : (Finset.univ.filter fun u : Rs => accU (skipOK l) l 0 u = false) = (Finset.univ.filter fun u : Rs => ∃ v, decodeHWotsTarget l 0 u = some v ∧ skipOK l v = true)ᶜ := by
    rw [Finset.compl_filter]
    refine Finset.filter_congr fun u _ => ?_
    change Option.any _ _ = false ↔ _
    cases decodeHWotsTarget l 0 u <;> simp
  have hc : Fintype.card Rs = 2 ^ 256 := by simp
  have h2 : (Finset.univ.filter fun u : Rs => accU (skipOK l) l 0 u = false).card + K_HIT_144 * N_SKIP l * 2 ^ 112 = 2 ^ 256 := by
    rw [e, ← h1, Finset.card_compl_add_card, hc]
  rw [rho, probEvent_uniformSample, hc]
  generalize (Finset.univ.filter fun u : Rs => accU (skipOK l) l 0 u = false).card = x at h2 ⊢
  generalize K_HIT_144 * N_SKIP l * 2 ^ 112 = y at h2 ⊢
  have h3 : (1 : ℝ) - (y : ℝ) / 2 ^ 256 = (x : ℝ) / (2 ^ 256 : ℕ) := by
    have : (x : ℝ) + y = 2 ^ 256 := by exact_mod_cast h2
    rw [Nat.cast_pow, Nat.cast_ofNat, eq_div_iff (by positivity), sub_mul, div_mul_cancel₀ _ (by positivity)]; linarith
  rw [h3, ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]

theorem rho_bounds {l : Nat} (hl : l < 4) (h0 : l ≠ 0) : ENNReal.ofReal (44999 / 45000) ≤ rho (accU (skipOK l) l 0) ∧ rho (accU (skipOK l) l 0) ≤ ENNReal.ofReal (56999 / 57000) := by
  obtain ⟨h1, h2⟩ := acc_count l hl h0
  rw [rho_eq hl]
  obtain ⟨y, hy⟩ : ∃ y, y = K_HIT_144 * N_SKIP l * 2 ^ 112 := ⟨_, rfl⟩
  rw [← hy] at h1 h2 ⊢
  have h1 : (y : ℝ) * 45000 ≤ 2 ^ 256 := by exact_mod_cast h1
  have h2 : (2 : ℝ) ^ 256 ≤ y * 57000 := by exact_mod_cast h2
  have a1 : (y : ℝ) / 2 ^ 256 ≤ 1 / 45000 := by rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
  have a2 : (1 : ℝ) / 57000 ≤ y / 2 ^ 256 := by rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
  exact ⟨ENNReal.ofReal_le_ofReal (by linarith), ENNReal.ofReal_le_ofReal (by linarith)⟩

theorem pow_lo : 45000 ^ 45000 ≤ 4 * 44999 ^ 45000 := by decide +kernel
theorem pow_hi : 2 * 56999 ^ 57000 ≤ 57000 ^ 57000 := by decide +kernel
theorem tops : ∀ l < 4, l ≠ 0 → mTop (l - 1) ≤ 45000 * 30 ∧ 57000 * 15 ≤ mTop (l - 1) := by decide

theorem real_lo : (1 : ℝ) / 4 ≤ (44999 / 45000) ^ 45000 := by
  rw [div_pow, div_le_div_iff₀ (by norm_num) (by positivity), one_mul, mul_comm]
  exact_mod_cast pow_lo
theorem real_hi : ((56999 : ℝ) / 57000) ^ 57000 ≤ 1 / 2 := by
  rw [div_pow, div_le_div_iff₀ (by positivity) (by norm_num), one_mul, mul_comm]
  exact_mod_cast pow_hi

/-- `unsent_dead`. -/
theorem dead (w : WotsLeaf) (h0 : w.l.val ≠ 0) : 1 / 2 ^ 60 ≤ Pr[fun f : TimeN → Rs => pairU (skipOK w.l.val) (stream f) w = none | $ᵗ (TimeN → Rs)] := by
  refine le_trans ?_ (unsent_law w h0).1
  refine le_trans ?_ (pow_le_pow_left₀ bot_le (rho_bounds w.l.isLt h0).1 _)
  rw [← ENNReal.ofReal_pow (by norm_num)]
  have h1 : ((1 : ℝ) / 4) ^ 30 ≤ (44999 / 45000) ^ mTop (w.l.val - 1) :=
    (pow_le_pow_left₀ (by norm_num) real_lo 30).trans (by rw [← pow_mul]; exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (tops _ w.l.isLt h0).1)
  refine le_trans (le_of_eq ?_) (ENNReal.ofReal_le_ofReal h1)
  rw [show ((1 : ℝ) / 4) ^ 30 = 1 / 2 ^ 60 by norm_num, ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_one, ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]

/-- The failure law with numbers: far below one half. -/
theorem fail_small (w : WotsLeaf) (h0 : w.l.val ≠ 0) : Pr[fun f : TimeN → Rs => pairU (skipOK w.l.val) (stream f) w = none | $ᵗ (TimeN → Rs)] ≤ ENNReal.ofReal (1 / 2 ^ 14) := by
  have hl := w.l.isLt
  refine (unsent_law w h0).2.trans ((add_le_add le_rfl (pow_le_pow_left₀ bot_le (rho_bounds w.l.isLt h0).2 _)).trans ?_)
  rw [← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_add (eU_nonneg _) (by positivity)]
  have h1 : ((56999 : ℝ) / 57000) ^ mTop (w.l.val - 1) ≤ (1 / 2) ^ 15 :=
    le_trans (by rw [← pow_mul]; exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (tops _ w.l.isLt h0).2) (pow_le_pow_left₀ (by positivity) real_hi 15)
  refine ENNReal.ofReal_le_ofReal ((add_le_add (eU_le (by omega)) h1).trans ?_)
  norm_num

/-- `unsent_alive`. -/
theorem alive (w : WotsLeaf) (h0 : w.l.val ≠ 0) : 1 / 2 ≤ Pr[fun f : TimeN → Rs => (pairU (skipOK w.l.val) (stream f) w).isSome | $ᵗ (TimeN → Rs)] := by
  have h1 := probEvent_compl ($ᵗ (TimeN → Rs)) fun f : TimeN → Rs => (pairU (skipOK w.l.val) (stream f) w).isSome = true
  have h2 : Pr[fun f : TimeN → Rs => ¬ (pairU (skipOK w.l.val) (stream f) w).isSome = true | $ᵗ (TimeN → Rs)] ≤ 1 / 2 := by
    refine le_trans (le_of_eq (congrArg (fun P => Pr[P | $ᵗ (TimeN → Rs)]) (funext fun f => by simp))) ((fail_small w h0).trans ?_)
    refine (ENNReal.ofReal_le_ofReal (show (1 : ℝ) / 2 ^ 14 ≤ 1 / 2 by norm_num)).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
  rw [probFailure_uniformSample, tsub_zero] at h1
  by_contra hc
  have := ENNReal.add_lt_add_of_lt_of_le (ne_top_of_le_ne_top (by simp) h2) (not_le.1 hc) h2
  rw [h1, ENNReal.add_halves] at this
  exact lt_irrefl _ this

end ShrincsGolfCandidate.S2769.Red.Leak
