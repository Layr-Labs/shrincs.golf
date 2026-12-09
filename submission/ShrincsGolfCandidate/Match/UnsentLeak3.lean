import ShrincsGolfCandidate.Match.UnsentLeak2
import ShrincsGolfCandidate.Match.UnsentLeakNum
import ShrincsGolfCandidate.Match.BudCode

/-!
# The searches below the leaves of every layer (`UnsentLeak3.lean`)
`unsent_law`: such a search fails with a chance of at most `ρ ^ upTop + upErr` (`err_all`, `err_fts`: twins, short lists, 14 refused words); below layer 0 the tree is the few-time top. `alive`: it succeeds at least half the time. `dead`: it fails with chance at least
`2 ^ -60`. An answer is accepted with chance between 1 / 57,000 and 1 / 46,000 (layer 0: 1 / 50,000 and 1 / 49,000). The carry of the leaf above does not matter (`Unsent4.evalU`), so a hidden sibling leaf cannot leak here.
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

/-- Root offers of the tree below a leaf of layer `l`: the few-time top below layer 0, tree `l - 1` above. -/
def upTop : Nat → Nat | 0 => mTop 4 | l + 1 => mTop l
/-- Failure slack of the tree below a leaf of layer `l`. -/
noncomputable def upErr : Nat → ℝ | 0 => eF | l + 1 => eU l

theorem sub_eq (w : WotsLeaf) (h0 : w.l.val ≠ 0) : ∃ (l : Fin 4) (tree : TreeN l.val), w.l.val = l.val + 1 ∧ l.val < 3 ∧ w.sub = .ht l tree := by
  have := w.l.isLt
  exact ⟨⟨w.l.val - 1, by omega⟩, _, by simp only; omega, by simp only; omega, dif_neg h0⟩

theorem shape_eq : ∀ l < 3, ∃ b tl tr, htShape l = .join b (mTop l) tl tr := fun l hl => by
  interval_cases l <;> exact ⟨_, _, _, rfl⟩
theorem times_ok : ∀ l < 3, mTop l + (htShape l).hard ≤ TIMES := by decide +kernel

theorem shape_fts : ∀ u, 4 ≤ u → u < 7 → ∃ b tl tr, ftsShape u = .join b (mTop 4) tl tr := fun u h4 h7 => by
  interval_cases u <;> exact ⟨_, _, _, rfl⟩
theorem times_fts : ∀ u < 7, 4 ≤ u → mTop 4 + (ftsShape u).hard ≤ TIMES := by decide +kernel

/-- Calls of the search do not collide, for any tree below a leaf. -/
theorem inj_gen (w : WotsLeaf) {t : Tr} {K : Nat} (hK : w.sub.height = K) (ha : AskInjAt (ctxOf v0 w.sub) t K 0) (hf : Signer.Fits t K) (notip : ∀ r, t ≠ .tip r) :
    AskInjAt (ctxU w (ctxOf v0 w.sub)) t K 0 := by
  subst hK
  have node : ∀ {j i n : Nat} (a b : Node), j ≠ w.sub.height → (ctxU w (ctxOf v0 w.sub)).ask j i n a b = (ctxOf v0 w.sub).ask j i n a b := fun {j i n} a b hj => by
    change (if j = w.sub.height then _ else _) = _
    rw [if_neg hj]
  have root : ∀ {i n : Nat} (a b : Node), (ctxU w (ctxOf v0 w.sub)).ask w.sub.height i n a b = msgQ w a b := fun a b => if_pos rfl
  have call : ∀ j i n a b, (ctxOf v0 w.sub).ask j i n a b = NodeCall.q ⟨w.sub, j, i, n, a, b⟩ := fun _ _ _ _ _ => by rw [PkB.ctx_ask]; rfl
  have low : ∀ {t : Tr} {k i j i' n : Nat}, 0 < k → Signer.Fits t (k - 1) → At t (k - 1) i j i' n → j ≠ k := fun h0 hf g => by have := (g.anc hf).1; omega
  have top : ∀ {i n : Nat}, At t w.sub.height 0 w.sub.height i n → i = 0 ∧ (n = 0 ∨ ∃ r, t = .tip r) := fun {i n} g => by
    clear ha notip node call
    cases t with
    | tip r => exact ⟨g.2.1, .inr ⟨r, rfl⟩⟩
    | join b m x y =>
      rcases g with g | g | g
      · exact ⟨g.2.1, .inl g.2.2⟩
      · exact absurd rfl (low hf.1 hf.2.1 g)
      · exact absurd rfl (low hf.1 hf.2.2 g)
  intro j j' i i' n n' a a' b b' g g' e
  by_cases hj : j = w.sub.height <;> by_cases hj' : j' = w.sub.height
  · subst hj; subst hj'
    rw [root, root] at e
    obtain ⟨-, e1, e2⟩ := msgQ_inj e
    obtain ⟨t1, t2 | ⟨r, t2⟩⟩ := top g
    · obtain ⟨s1, s2 | ⟨r, s2⟩⟩ := top g'
      · exact ⟨rfl, t1.trans s1.symm, t2.trans s2.symm, e1, e2⟩
      · exact absurd s2 (notip r)
    · exact absurd t2 (notip r)
  · subst hj; rw [root, node _ _ hj', call] at e; exact absurd e.symm (node_ne_msg _ _ _ _)
  · subst hj'; rw [root, node _ _ hj, call] at e; exact absurd e (node_ne_msg _ _ _ _)
  · rw [node _ _ hj, node _ _ hj'] at e; exact ha _ _ _ _ _ _ _ _ _ _ g g' e

theorem tree_lt {l : Fin 4} (tree : TreeN l.val) : tree.val < 2 ^ 64 :=
  tree.isLt.trans_le (Nat.pow_le_pow_right (by norm_num) ((PkI.bits_le l).trans (by norm_num)))

/-- Calls of the search do not collide: a tree of layers 0 to 2. -/
theorem inj_up (w : WotsLeaf) {l : Fin 4} {tree : TreeN l.val} (hs : w.sub = .ht l tree) : AskInjAt (ctxU w (ctxOf v0 w.sub)) (htShape l.val) (htHeight l.val) 0 := by
  obtain ⟨a1, a2⟩ := ask_ht l.val tree.val l.isLt (tree_lt tree) (leafVals v0 l tree)
  refine inj_gen w (by rw [hs]; rfl) (by rw [hs]; exact a1) a2 fun r e => ?_
  have := (ok_ht l.val l.isLt).2; rw [e] at this; exact absurd this (lt_irrefl _)

/-- Calls of the search do not collide: the few-time top below layer 0. -/
theorem inj_fts (w : WotsLeaf) {pos : PosN} (hs : w.sub = .fts pos) : AskInjAt (ctxU w (ctxOf v0 w.sub)) (ftsShape (posULog pos.val)) (posULog pos.val) 0 := by
  have h4 : 4 ≤ posULog pos.val := Nat.le_add_right _ _
  have h7 : posULog pos.val < 7 := Nat.lt_succ_of_le (posULog_le _)
  obtain ⟨a1, a2⟩ := ask_fts pos.val _ h4 h7 (ownerTops v0 pos)
  refine inj_gen w (by rw [hs]; rfl) (by rw [hs]; exact a1) a2 fun r e => ?_
  have := (ok_fts _ h7 h4).2; rw [e] at this; exact absurd this (lt_irrefl _)

open Classical in
/-- Message calls of `w`. -/
noncomputable def isMsg (w : WotsLeaf) (q : Query) : Bool := decide (∃ a b, q = msgQ w a b)

/-- Refused words: at most one answer in `4,800,000`. -/
theorem bad_count : ∀ l < 4, N_SKIP l ≤ N_HTX l ∧ K_HIT_144 * (N_HTX l - N_SKIP l) * 2 ^ 112 * 4800000 ≤ 2 ^ 256 := by decide +kernel

theorem sig_le {l cr : Nat} (hl : l < 4) (hc : cr < htCarryT l) : sig (accU (skipOK l) l cr).bad ≤ ENNReal.ofReal (1 / 4800000) := by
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
  have h3 : (y : ℝ) * 4800000 ≤ 2 ^ 256 := by exact_mod_cast h2
  have h4 : (y : ℝ) / (2 ^ 256 : ℕ) ≤ 1 / 4800000 := by
    rw [Nat.cast_pow, Nat.cast_ofNat, div_le_div_iff₀ (by positivity) (by positivity)]; linarith
  refine le_of_eq_of_le ?_ (ENNReal.ofReal_le_ofReal h4)
  rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]

theorem top_le : ∀ l < 3, mTop l ≤ 75000 * 18 := by decide

/-- **`SKIP_K + 1` refused words** among `m` offers. -/
theorem many_gen {l cr m : Nat} (hl : l < 4) (hc : cr < htCarryT l) (hm : m ≤ 75000 * 18) : many (accU (skipOK l) l cr) m ≤ ENNReal.ofReal (1 / 2 ^ 56) := by
  have h1 : 1 + sig (accU (skipOK l) l cr).bad * 64 ≤ ENNReal.ofReal (1 + 1 / 75000) := by
    refine (add_le_add_right (mul_le_mul_left (sig_le hl hc) 64) 1).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_add (by norm_num) (by positivity), ENNReal.ofReal_one, ← ENNReal.ofReal_ofNat 64, ← ENNReal.ofReal_mul (by positivity)]
    norm_num
  have h2 : ((1 : ℝ) + 1 / 75000) ^ 75000 ≤ 2.7182818286 := by
    refine (pow_le_pow_left₀ (by positivity) ((add_comm _ _).trans_le (Real.add_one_le_exp _)) _).trans ?_
    rw [← Real.exp_nat_mul, show ((75000 : ℕ) : ℝ) * (1 / 75000) = 1 by norm_num]
    exact Real.exp_one_lt_d9.le
  have h3 : ((1 : ℝ) + 1 / 75000) ^ m ≤ 2.7182818286 ^ 18 :=
    (pow_le_pow_right₀ (by norm_num) hm).trans (by rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) h2 18)
  unfold many
  refine (ENNReal.div_le_div_right (pow_le_pow_left₀ bot_le h1 _) _).trans ?_
  rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_ofNat 64, ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_div_of_pos (by positivity)]
  refine ENNReal.ofReal_le_ofReal ((div_le_div_of_nonneg_right h3 (by positivity)).trans ?_)
  norm_num [SKIP_K]

theorem many_le {l cr : Nat} (hl : l < 3) (hc : cr < htCarryT (l + 1)) : many (accU (skipOK (l + 1)) (l + 1) cr) (mTop l) ≤ ENNReal.ofReal (1 / 2 ^ 56) :=
  many_gen (by omega) hc (top_le l hl)

/-- Twins, short lists and refused words together. -/
theorem err_all {l cr : Nat} (hl : l < 3) (hc : cr < htCarryT (l + 1)) (x : ℝ≥0∞) :
    ENNReal.ofReal (Match.errG (1 / 2 ^ 126) (shp (htShape l))) + (x + many (accU (skipOK (l + 1)) (l + 1) cr) (mTop l)) ≤ ENNReal.ofReal (eU l) + x := by
  refine (add_le_add (ENNReal.ofReal_le_ofReal (errG_up hl)) (add_le_add_right (many_le hl hc) x)).trans (le_of_eq_of_le ?_ (add_le_add_left (ENNReal.ofReal_le_ofReal (show wHt l + 1 / 2 ^ 85 + 1 / 2 ^ 56 ≤ eU l by unfold eU; linarith [show (1 : ℝ) / 2 ^ 85 + 1 / 2 ^ 56 ≤ 1 / 2 ^ 55 by norm_num])) x))
  rw [ENNReal.ofReal_add (add_nonneg (by unfold wHt; split <;> positivity) (by positivity)) (by positivity)]; ring

/-- Twins, short lists and refused words together: the few-time top. -/
theorem err_fts {u l cr : Nat} (h4 : 4 ≤ u) (h7 : u < 7) (h0 : l = 0) (hc : cr < htCarryT l) (x : ℝ≥0∞) :
    ENNReal.ofReal (Match.errG (1 / 2 ^ 126) (shp (ftsShape u))) + (x + many (accU (skipOK l) l cr) (mTop 4)) ≤ ENNReal.ofReal eF + x := by
  subst h0
  refine (add_le_add (ENNReal.ofReal_le_ofReal (errG_fts h4 h7)) (add_le_add_right (many_gen (by omega) hc (by decide)) x)).trans (le_of_eq_of_le ?_ (add_le_add_left (ENNReal.ofReal_le_ofReal (show wFts + 1 / 2 ^ 85 + 1 / 2 ^ 56 ≤ eF by unfold eF; linarith [show (1 : ℝ) / 2 ^ 85 + 1 / 2 ^ 56 ≤ 1 / 2 ^ 55 by norm_num])) x))
  rw [ENNReal.ofReal_add (add_nonneg (by unfold wFts; positivity) (by positivity)) (by positivity)]; ring

/-- The failure law of one search, for any tree below a leaf. -/
theorem law_core (w : WotsLeaf) {b n : Nat} {tl tr : Tr} {lo hi : Nat} (e1 : w.sub.shape = .join b n tl tr) (hk : 0 < w.sub.height)
    (ha : AskInjAt (ctxOf v0 w.sub) (.join b n tl tr) w.sub.height 0) (ho : okb lo hi (.join b n tl tr) w.sub.height = true) (hT : n + (Tr.join b n tl tr).hard ≤ TIMES) :
    rho (accU (skipOK w.l.val) w.l.val 0) ^ n ≤ Pr[fun f : TimeN → Rs => pairU (skipOK w.l.val) (stream f) w = none | $ᵗ (TimeN → Rs)] ∧
    Pr[fun f : TimeN → Rs => pairU (skipOK w.l.val) (stream f) w = none | $ᵗ (TimeN → Rs)] ≤
      ENNReal.ofReal (Match.errG (1 / 2 ^ 126) (shp (.join b n tl tr))) + (rho (accU (skipOK w.l.val) w.l.val 0) ^ n + many (accU (skipOK w.l.val) w.l.val 0) n) := by
  obtain ⟨f1, f2, f3, _⟩ := okb_sound ho
  have hi := inj_gen w rfl ha f1 fun r e => by cases e
  have nd := once_hash (skipOK w.l.val) w
  have e3 : ∀ f : TimeN → Rs, pairU (skipOK w.l.val) (stream f) w =
      (runS (stream f) (fullU (ctxU w (ctxOf v0 w.sub)) (accU (skipOK w.l.val) w.l.val 0) (.join b n tl tr) w.sub.height) 0).1 := fun f => by
    unfold pairU; rw [e1]; exact (sim_full _ _ _ _ _ _ 0).1
  have hM : ∀ a b, isMsg w ((ctxU w (ctxOf v0 w.sub)).ask w.sub.height 0 0 a b) = true := fun a b => by
    rw [ask_root _ 0]; exact decide_eq_true ⟨a, b, rfl⟩
  have hN : ∀ j < w.sub.height, ∀ i n a b, isMsg w ((ctxU w (ctxOf v0 w.sub)).ask j i n a b) = false := fun j hj i n a b => by
    refine decide_eq_false fun ⟨a', b', e⟩ => node_ne_msg ⟨w.sub, j, i, n, a, b⟩ w a' b' (Eq.trans ?_ e)
    change _ = if j = w.sub.height then _ else _
    rw [if_neg (by omega), PkB.ctx_ask]; rfl
  rw [e1] at nd
  simp only [e3]
  exact ⟨fail_ge hk hM hN nd hT, fail_le hk hM hN nd hT hi f1 f2 f3⟩

/-- Both bounds for the failure of one search below a leaf of any layer. -/
theorem unsent_law (w : WotsLeaf) :
    rho (accU (skipOK w.l.val) w.l.val 0) ^ upTop w.l.val ≤ Pr[fun f : TimeN → Rs => pairU (skipOK w.l.val) (stream f) w = none | $ᵗ (TimeN → Rs)] ∧
    Pr[fun f : TimeN → Rs => pairU (skipOK w.l.val) (stream f) w = none | $ᵗ (TimeN → Rs)] ≤
      ENNReal.ofReal (upErr w.l.val) + rho (accU (skipOK w.l.val) w.l.val 0) ^ upTop w.l.val := by
  have hc : 0 < htCarryT w.l.val := (PkACD.nums w.l).2.1
  by_cases h0 : w.l.val = 0
  · obtain ⟨pos, hs⟩ : ∃ pos, w.sub = .fts pos := ⟨_, dif_pos h0⟩
    have hh : w.sub.height = posULog pos.val := by rw [hs]; rfl
    have h4 : 4 ≤ posULog pos.val := Nat.le_add_right _ _
    have h7 : posULog pos.val < 7 := Nat.lt_succ_of_le (posULog_le _)
    obtain ⟨b, tl, tr, hj⟩ := shape_fts _ h4 h7
    have e1 : w.sub.shape = .join b (mTop 4) tl tr := by rw [hs, ← hj]; rfl
    have ha : AskInjAt (ctxOf v0 w.sub) (.join b (mTop 4) tl tr) w.sub.height 0 := by
      rw [hh, ← hj, hs]; exact (ask_fts pos.val _ h4 h7 _).1
    have ho : okb 0 0 (.join b (mTop 4) tl tr) w.sub.height = true := by rw [hh, ← hj]; exact (ok_fts _ h7 h4).1
    have hT : mTop 4 + (Tr.join b (mTop 4) tl tr).hard ≤ TIMES := by rw [← hj]; exact times_fts _ h7 h4
    obtain ⟨g1, g2⟩ := law_core w e1 (by omega) ha ho hT
    have eu : upTop w.l.val = mTop 4 := by rw [h0]; rfl
    have ee : upErr w.l.val = eF := by rw [h0]; rfl
    rw [eu, ee]
    refine ⟨g1, g2.trans ?_⟩
    rw [← hj]
    exact err_fts h4 h7 h0 hc _
  · obtain ⟨l, tree, hl, hl3, hs⟩ := sub_eq w h0
    obtain ⟨b, tl, tr, hj⟩ := shape_eq l.val hl3
    have hh : w.sub.height = htHeight l.val := by rw [hs]; rfl
    have e1 : w.sub.shape = .join b (mTop l.val) tl tr := by rw [hs, ← hj]; rfl
    have ha : AskInjAt (ctxOf v0 w.sub) (.join b (mTop l.val) tl tr) w.sub.height 0 := by
      rw [hh, ← hj, hs]; exact (ask_ht l.val tree.val l.isLt (tree_lt tree) _).1
    have ho : okb 1 2 (.join b (mTop l.val) tl tr) w.sub.height = true := by rw [hh, ← hj]; exact (ok_ht l.val l.isLt).1
    have hT : mTop l.val + (Tr.join b (mTop l.val) tl tr).hard ≤ TIMES := by rw [← hj]; exact times_ok l.val hl3
    have hk : 0 < w.sub.height := by rw [hh]; unfold htHeight; split <;> norm_num
    obtain ⟨g1, g2⟩ := law_core w e1 hk ha ho hT
    have eu : upTop w.l.val = mTop l.val := by rw [hl]; rfl
    have ee : upErr w.l.val = eU l.val := by rw [hl]; rfl
    rw [eu, ee]
    refine ⟨g1, g2.trans ?_⟩
    have := err_all hl3 (by rw [← hl]; exact hc) (rho (accU (skipOK w.l.val) w.l.val 0) ^ mTop l.val)
    rwa [← hl, hj] at this

/-! ### Numbers -/

theorem acc_count : ∀ l < 4, l ≠ 0 → K_HIT_144 * N_SKIP l * 2 ^ 112 * 46000 ≤ 2 ^ 256 ∧ 2 ^ 256 ≤ K_HIT_144 * N_SKIP l * 2 ^ 112 * 57000 := by decide +kernel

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

theorem rho_bounds {l : Nat} (hl : l < 4) (h0 : l ≠ 0) : ENNReal.ofReal (45999 / 46000) ≤ rho (accU (skipOK l) l 0) ∧ rho (accU (skipOK l) l 0) ≤ ENNReal.ofReal (56999 / 57000) := by
  obtain ⟨h1, h2⟩ := acc_count l hl h0
  rw [rho_eq hl]
  obtain ⟨y, hy⟩ : ∃ y, y = K_HIT_144 * N_SKIP l * 2 ^ 112 := ⟨_, rfl⟩
  rw [← hy] at h1 h2 ⊢
  have h1 : (y : ℝ) * 46000 ≤ 2 ^ 256 := by exact_mod_cast h1
  have h2 : (2 : ℝ) ^ 256 ≤ y * 57000 := by exact_mod_cast h2
  have a1 : (y : ℝ) / 2 ^ 256 ≤ 1 / 46000 := by rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
  have a2 : (1 : ℝ) / 57000 ≤ y / 2 ^ 256 := by rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
  exact ⟨ENNReal.ofReal_le_ofReal (by linarith), ENNReal.ofReal_le_ofReal (by linarith)⟩

theorem rho_bounds0 : ENNReal.ofReal (48999 / 49000) ≤ rho (accU (skipOK 0) 0 0) ∧ rho (accU (skipOK 0) 0 0) ≤ ENNReal.ofReal (49999 / 50000) := by
  obtain ⟨h1, h2⟩ := acc_count0
  rw [rho_eq (by norm_num)]
  obtain ⟨y, hy⟩ : ∃ y, y = K_HIT_144 * N_SKIP 0 * 2 ^ 112 := ⟨_, rfl⟩
  rw [← hy] at h1 h2 ⊢
  have h1 : (y : ℝ) * 49000 ≤ 2 ^ 256 := by exact_mod_cast h1
  have h2 : (2 : ℝ) ^ 256 ≤ y * 50000 := by exact_mod_cast h2
  have a1 : (y : ℝ) / 2 ^ 256 ≤ 1 / 49000 := by rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
  have a2 : (1 : ℝ) / 50000 ≤ y / 2 ^ 256 := by rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
  exact ⟨ENNReal.ofReal_le_ofReal (by linarith), ENNReal.ofReal_le_ofReal (by linarith)⟩

theorem pow_lo : 46000 ^ 46000 ≤ 4 * 45999 ^ 46000 := by decide +kernel
theorem pow_hi : 2 * 56999 ^ 57000 ≤ 57000 ^ 57000 := by decide +kernel
theorem tops : ∀ l < 3, mTop l ≤ 46000 * 30 ∧ 57000 * 15 ≤ mTop l := by decide

theorem real_lo : (1 : ℝ) / 4 ≤ (45999 / 46000) ^ 46000 := by
  rw [div_pow, div_le_div_iff₀ (by norm_num) (by positivity), one_mul, mul_comm]
  exact_mod_cast pow_lo
theorem real_hi : ((56999 : ℝ) / 57000) ^ 57000 ≤ 1 / 2 := by
  rw [div_pow, div_le_div_iff₀ (by positivity) (by norm_num), one_mul, mul_comm]
  exact_mod_cast pow_hi

/-- The bounds on `ρ ^ upTop` for each layer. -/
theorem rho_pow (w : WotsLeaf) : ENNReal.ofReal (1 / 2 ^ 60) ≤ rho (accU (skipOK w.l.val) w.l.val 0) ^ upTop w.l.val ∧
    rho (accU (skipOK w.l.val) w.l.val 0) ^ upTop w.l.val ≤ ENNReal.ofReal (1 / 2 ^ 15) := by
  have hl := w.l.isLt
  generalize w.l.val = l at hl ⊢
  rcases l with _ | l
  · obtain ⟨r1, r2⟩ := rho_bounds0
    refine ⟨le_trans ?_ (pow_le_pow_left₀ bot_le r1 _), (pow_le_pow_left₀ bot_le r2 _).trans ?_⟩ <;> rw [← ENNReal.ofReal_pow (by norm_num)] <;>
      refine ENNReal.ofReal_le_ofReal ?_
    · exact (show (1 : ℝ) / 2 ^ 60 ≤ 1 / 2 ^ 28 by norm_num).trans rho0_lo
    · exact rho0_hi.trans (by norm_num)
  · obtain ⟨r1, r2⟩ := rho_bounds hl (Nat.succ_ne_zero l)
    obtain ⟨t1, t2⟩ := tops l (by omega)
    refine ⟨le_trans ?_ (pow_le_pow_left₀ bot_le r1 _), (pow_le_pow_left₀ bot_le r2 _).trans ?_⟩ <;> rw [← ENNReal.ofReal_pow (by norm_num)] <;>
      refine ENNReal.ofReal_le_ofReal ?_
    · refine le_trans (le_of_eq (by norm_num)) ((pow_le_pow_left₀ (by norm_num) real_lo 30).trans ?_)
      rw [← pow_mul]; exact pow_le_pow_of_le_one (by norm_num) (by norm_num) t1
    · refine le_trans (by rw [← pow_mul]; exact pow_le_pow_of_le_one (by norm_num) (by norm_num) t2) ((pow_le_pow_left₀ (by positivity) real_hi 15).trans (le_of_eq (by norm_num)))

theorem upErr_le (l : Nat) (hl : l < 4) : upErr l ≤ 1 / 2 ^ 28 := by
  rcases l with _ | l
  · exact eF_le
  · exact (eU_le (by omega)).trans (by norm_num)
theorem upErr_nonneg (l : Nat) : 0 ≤ upErr l := by
  rcases l with _ | l
  · exact eF_nonneg
  · exact eU_nonneg _

/-- `unsent_dead`. -/
theorem dead (w : WotsLeaf) : 1 / 2 ^ 60 ≤ Pr[fun f : TimeN → Rs => pairU (skipOK w.l.val) (stream f) w = none | $ᵗ (TimeN → Rs)] := by
  refine le_trans (le_of_eq ?_) ((rho_pow w).1.trans (unsent_law w).1)
  rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_one, ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]

/-- The failure law with numbers: far below one half. -/
theorem fail_small (w : WotsLeaf) : Pr[fun f : TimeN → Rs => pairU (skipOK w.l.val) (stream f) w = none | $ᵗ (TimeN → Rs)] ≤ ENNReal.ofReal (1 / 2 ^ 14) := by
  refine (unsent_law w).2.trans ((add_le_add le_rfl (rho_pow w).2).trans ?_)
  rw [← ENNReal.ofReal_add (upErr_nonneg _) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ((add_le_add (upErr_le _ w.l.isLt) le_rfl).trans ?_)
  norm_num

/-- `unsent_alive`. -/
theorem alive (w : WotsLeaf) : 1 / 2 ≤ Pr[fun f : TimeN → Rs => (pairU (skipOK w.l.val) (stream f) w).isSome | $ᵗ (TimeN → Rs)] := by
  have h1 := probEvent_compl ($ᵗ (TimeN → Rs)) fun f : TimeN → Rs => (pairU (skipOK w.l.val) (stream f) w).isSome = true
  have h2 : Pr[fun f : TimeN → Rs => ¬ (pairU (skipOK w.l.val) (stream f) w).isSome = true | $ᵗ (TimeN → Rs)] ≤ 1 / 2 := by
    refine le_trans (le_of_eq (congrArg (fun P => Pr[P | $ᵗ (TimeN → Rs)]) (funext fun f => by simp))) ((fail_small w).trans ?_)
    refine (ENNReal.ofReal_le_ofReal (show (1 : ℝ) / 2 ^ 14 ≤ 1 / 2 by norm_num)).trans (le_of_eq ?_)
    rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one, ENNReal.ofReal_ofNat]
  rw [probFailure_uniformSample, tsub_zero] at h1
  by_contra hc
  have := ENNReal.add_lt_add_of_lt_of_le (ne_top_of_le_ne_top (by simp) h2) (not_le.1 hc) h2
  rw [h1, ENNReal.add_halves] at this
  exact lt_irrefl _ this

end ShrincsGolfCandidate.S2769.Red.Leak
