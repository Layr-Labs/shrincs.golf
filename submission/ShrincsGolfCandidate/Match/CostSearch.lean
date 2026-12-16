-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.Match.CostRoot
import ShrincsGolfCandidate.Match.SignerCaps

/-! Exponential cost of a search dominated by searchM on a good table.
Charge the modular comparison only once on the bad-table branch. -/

namespace ShrincsGolfCandidate.S2769.Signer

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery compBlocks compBlocks_bind compBlocks_pure)
open ShrincsGolfCandidate.S2795.Budgets
open ShrincsGolfCandidate.Match (Shp Goodn lzy errF errG Mo pT pE pr_nonneg good_fail_of_tail total_moment TailAt pr)
open ShrincsGolfCandidate.Match.Shp (Inp Orc)
open ShrincsGolfCandidate.Match.Cost (S S_pos rate pwL pwL_le)
open scoped ENNReal BigOperators

attribute [local irreducible] merkleNodeOf

/-! ### The second phase is rare -/

/-- Sum of the squared list lengths. -/
def sqs : Shp → ℕ
  | .tip _ => 0
  | .join _ _ l r => sqs l + sqs r + (2 * l.cap) ^ 2

theorem errG_le {κ : ℝ} (κ0 : 0 ≤ κ) : ∀ s : Shp, errG κ s ≤ errF κ s + sqs s * κ
  | .tip _ => by simp [errG, errF, sqs]
  | .join b n l r => by
    have h1 := errG_le κ0 l
    have h2 := errG_le κ0 r
    have h3 : 0 ≤ pE b l.cap n := (pr_nonneg _).trans (le_max_left _ _)
    have h4 : 0 ≤ ((4 * l.cap : ℕ) : ℝ) ^ 2 * (κ * pE b l.cap n) + ((4 * l.cap : ℕ) : ℝ) ^ 4 * κ ^ 2 := by positivity
    simp only [errG, errF, sqs]
    push_cast at h4 ⊢
    nlinarith

theorem fresh_of {c : Ctx} {ch : RCache} (h : ∀ k' i n a b, ch (c.ask k' i n a b) = none) (t : Tr) (k : Nat) : Fresh c t k ch := by
  have hi : ∀ (t : Tr) (k i : Nat) (x : Inp Node (shp t)), ch (iq c t k i x) = none := fun t k i x => by
    cases t <;> exact h _ _ _ _ _
  have hq : ∀ (t : Tr) (k i : Nat) (x : Cel (shp t)), ch (cq c t k i x) = none := by
    intro t
    induction t with
    | tip r => exact fun _ _ x => x.elim
    | join b n l r hl hr =>
      intro k i x
      rcases x with (x | x) | (x | x)
      exacts [hl _ _ x, hi _ _ _ x, hr _ _ x, hi _ _ _ x]
  exact hq t k 0

section
variable {α : Type} (c : Ctx)

open Classical in
/-- **Any program that does no worse than `searchM`**: on a good table it makes at most as many calls, and never more than `Tr.hard`. -/
theorem V_like_of_tail (plain : Plain c) (p : OracleComp HashSpec α) {t : Tr} {k : Nat} (ht : 0 < t.hard) (hc : AskInjAt c t k 0) (hf : Fits t k) (hw : WFt t) (ρ : ℝ) (hρ : 1 ≤ ρ) (hb : TailAt merkleNodeOf rsd ρ (shp t)) (h1 : One c)
    (hg : ∀ h : Hash, Gd h c t k 0 → compBlocks h p ≤ compBlocks h (searchM c t k)) (hh : ∀ h : Hash, compBlocks h p ≤ t.hard) {c0 : RCache}
    (h0 : Fresh c t k c0) (z : ℝ) (hz : 1 ≤ z) :
    V (ENNReal.ofReal z) p c0 ≤ ENNReal.ofReal (Mo merkleNodeOf rsd z (shp t) 1 + ρ * errG (1 / 2 ^ 126) (shp t) * z ^ t.hard) := by
  cases t with
  | tip r => exact absurd ht (lt_irrefl _)
  | join b n tl tr =>
    set t := Tr.join b n tl tr with hT
    have z0 : 0 ≤ z := by linarith
    set Q := footprint (countBlocks p) ∪ Finset.univ.image (cq c t k 0)
    set N : Orc Node Ans (shp t) → ℕ := fun o => if Goodn merkleNodeOf rsd (shp t) o then min (lzy merkleNodeOf rsd (shp t) 1 o) t.hard else t.hard
    have hN : ∀ h : Hash, compBlocks h p ≤ N (orcT h c t k 0).1 := fun h => by
      simp only [N]
      split_ifs with g
      · refine le_min ((hg h ((Gd_iff h c plain t k 0).2 g)).trans ?_) (hh h)
        rw [blocks_search2 c plain h1]
        exact (search2_lazy h c plain b n tl tr k hw g).le
      · exact hh h
    unfold V
    rw [ev_run (countBlocks p) Q Finset.subset_union_left c0 fun r => ENNReal.ofReal z ^ r.2]
    refine le_trans (expectedValue_mono _ fun g => ?_) ((ev_orc c hc hf h0 Q (fun x => Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ x)))
      (fun o => z ^ N o) fun o => by positivity).le.trans (ENNReal.ofReal_le_ofReal ?_))
    · rw [evalWithAnswerFn_countBlocks, ← ENNReal.ofReal_pow z0]
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_right₀ hz (hN _))
    · refine (total_moment merkleNodeOf rsd z hz (shp t) t.hard N (fun o ho => ?_) fun o => ?_).trans (add_le_add_right (mul_le_mul_of_nonneg_right
        (good_fail_of_tail merkleNodeOf rsd (1 / 2 ^ 126) share_merkle ρ hρ (shp t) hw.shp hb) (by positivity)) _)
      · simp only [N, if_pos ho]; exact min_le_left _ _
      · simp only [N]; split_ifs; exacts [min_le_right _ _, le_rfl]

theorem V_like_le (plain : Plain c) (p : OracleComp HashSpec α) {t : Tr} {k : Nat} (ht : 0 < t.hard) (hc : AskInjAt c t k 0) (hf : Fits t k) (hw : WFt t) (hb : Bits t) (h1 : One c)
    (hg : ∀ h : Hash, Gd h c t k 0 → compBlocks h p ≤ compBlocks h (searchM c t k)) (hh : ∀ h : Hash, compBlocks h p ≤ t.hard) {c0 : RCache}
    (h0 : Fresh c t k c0) (z : ℝ) (hz : 1 ≤ z) :
    V (ENNReal.ofReal z) p c0 ≤ ENNReal.ofReal (Mo merkleNodeOf rsd z (shp t) 1 + errG (1 / 2 ^ 126) (shp t) * z ^ t.hard) := by
  simpa only [one_mul] using V_like_of_tail c plain p ht hc hf hw 1 le_rfl hb.bal.tail h1 hg hh h0 z hz

end

/-- **What a search must satisfy**: at most the calls of `searchM` on a good table, and never more than `Tr.hard`. Only for trees whose calls differ. -/
structure Like (S : Ctx → Tr → Nat → OracleComp HashSpec (Option (VT × VT))) : Prop where
  good : ∀ (h : Hash) (c : Ctx) (t : Tr) (k : Nat), Plain c → One c → AskInjAt c t k 0 → Fits t k → WFt t → Gd h c t k 0 → compBlocks h (S c t k) ≤ compBlocks h (searchM c t k)
  hard : ∀ (h : Hash) (c : Ctx) (t : Tr) (k : Nat), Plain c → One c → AskInjAt c t k 0 → Fits t k → WFt t → compBlocks h (S c t k) ≤ t.hard

theorem like_searchM : Like searchM := ⟨fun _ _ _ _ _ _ _ _ _ _ => le_rfl, fun h c t k plain h1 _ _ _ => blocks_search2_le c plain h1 h t k⟩

/-- `Bud.SearchCostS`, stated here so that this file does not need the budget files. -/
def Pays (S : Ctx → Tr → Nat → OracleComp HashSpec (Option (VT × VT))) (z : ℝ≥0∞) (c : Ctx) (t : Tr) (k x : Nat) : Prop :=
  ∀ ch, (∀ k' i n a b, ch (c.ask k' i n a b) = none) → V z (S c t k) ch ≤ z ^ x

variable {S' : Ctx → Tr → Nat → OracleComp HashSpec (Option (VT × VT))}

/-- From a bound `R` for the lazy phase to whole calls. -/
theorem cost_of (hS : Like S') {c : Ctx} {t : Tr} {k x Q R a : Nat} {z : ℝ} (plain : Plain c) (ht : 0 < t.hard) (hc : AskInjAt c t k 0) (hf : Fits t k) (hw : WFt t) (hb : Bits t) (h1 : One c)
    (hz : 1 ≤ z) (hQ : z ^ Q = 2 ^ 16) (hh : t.hard ≤ Q) (hs : sqs (shp t) ≤ 2 ^ 40) (he : errF (1 / 2 ^ 126) (shp t) ≤ 1 / 2 ^ 100)
    (hR : Mo merkleNodeOf rsd z (shp t) 1 ≤ R / S) (ha : a ≤ z * S) (hx : x < 2 ^ 15) (hn : Nat.ble (R + 1) (pwL a 15 x) = true) :
    Pays S' (ENNReal.ofReal z) c t k x := by
  intro ch hch
  have s := S_pos
  refine (V_like_le c plain _ ht hc hf hw hb h1 (fun h => hS.good h c t k plain h1 hc hf hw) (fun h => hS.hard h c t k plain h1 hc hf hw) (fresh_of hch t k) z hz).trans ?_
  rw [← ENNReal.ofReal_pow (by linarith)]
  refine ENNReal.ofReal_le_ofReal ?_
  have g1 : errG (1 / 2 ^ 126) (shp t) ≤ 1 / 2 ^ 85 := by
    refine (errG_le (by positivity) (shp t)).trans ?_
    have : (sqs (shp t) : ℝ) ≤ 2 ^ 40 := by exact_mod_cast hs
    have : (sqs (shp t) : ℝ) * (1 / 2 ^ 126) ≤ 2 ^ 40 * (1 / 2 ^ 126) := mul_le_mul_of_nonneg_right this (by positivity)
    have e : (1 : ℝ) / 2 ^ 100 + 2 ^ 40 * (1 / 2 ^ 126) ≤ 1 / 2 ^ 85 := by norm_num
    linarith
  have g2 : z ^ t.hard ≤ 2 ^ 16 := by rw [← hQ]; exact pow_le_pow_right₀ hz hh
  have g3 : errG (1 / 2 ^ 126) (shp t) * z ^ t.hard ≤ 1 / S := by
    refine (mul_le_mul g1 g2 (by positivity) (by positivity)).trans ?_
    norm_num [S]
  have g4 : ((R + 1 : ℕ) : ℝ) ≤ z ^ x * S :=
    le_trans (by exact_mod_cast Nat.le_of_ble_eq_true hn) (pwL_le (by linarith) ha 15 x hx)
  have g5 : (R : ℝ) / S + 1 / S ≤ z ^ x := by
    rw [← add_div, div_le_iff₀ s]; exact_mod_cast g4
  linarith

/-! ### Rates -/

/-- Rate of a budget. -/
noncomputable def zR (Q : Nat) : ℝ := (2 : ℝ) ^ ((16 : ℝ) / Q)
theorem zR_one (Q : Nat) : 1 ≤ zR Q := Real.one_le_rpow (by norm_num) (by positivity)
theorem zR_pow {Q : Nat} (h : Q ≠ 0) : zR Q ^ Q = 2 ^ 16 := by
  have : (Q : ℝ) ≠ 0 := by exact_mod_cast h
  rw [zR, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), div_mul_cancel₀ _ this]; norm_num

theorem zS_rate : zR 3744996 * S ≤ (18446798701602677395 : ℕ) ∧ ((18446798701602677371 : ℕ) : ℝ) ≤ zR 3744996 * S :=
  rate (by have := zR_one 3744996; linarith) (by norm_num) (by norm_num) (zR_pow (by norm_num)) (by decide +kernel) (by decide +kernel)
theorem zK_rate : zR 395263 * S ≤ (18447261662779191468 : ℕ) ∧ ((18447261662779191444 : ℕ) : ℝ) ≤ zR 395263 * S :=
  rate (by have := zR_one 395263; linarith) (by norm_num) (by norm_num) (zR_pow (by norm_num)) (by decide +kernel) (by decide +kernel)

theorem weak {x : ℝ} {n : Nat} (h : x ≤ 1 / 2 ^ n) (hn : 100 ≤ n) : x ≤ 1 / 2 ^ 100 :=
  h.trans (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hn))

theorem one_ht' (l tree : Nat) (nds : List (List Node)) : One (htCtx l tree nds) := fun k i n a b => by
  simp only [htCtx]
  split <;> rfl
theorem one_fts' (pos : Nat) (tops : List (Node × Node)) (ds : List Nat) : One (ftsCtx pos tops ds) :=
  fun k i n a b => by match k with | 0 | 1 | 2 | 3 | _ + 4 => rfl

open Match2769.Offers (search listErr)
open ShrincsGolfCandidate.S2769.BiasedJoin (bound)

/-- The extra diagonal term in the lazy estimate fits in the list allowance. -/
theorem row_errG (i : Nat) (hi : i < 7) :
    errG (1 / 2 ^ 126) (shp (search i)) ≤ (listErr i : ℝ) + 1 / 2^86 := by
  have hs : sqs (shp (search i)) ≤ 2^40 := by interval_cases i <;> decide +kernel
  have hs' : (sqs (shp (search i)) : ℝ) ≤ 2^40 := by exact_mod_cast hs
  refine (errG_le (by positivity) _).trans (add_le_add (list_error i hi) ?_)
  exact (mul_le_mul_of_nonneg_right hs' (by positivity : (0 : ℝ) ≤ 1 / 2^126)).trans (by norm_num)

theorem row_bad (i : Nat) (hi : i < 7) :
    pr (fun o : Orc Node Ans (shp (search i)) => ¬ Goodn merkleNodeOf rsd (shp (search i)) o) ≤
      bound * ((listErr i : ℝ) + 1 / 2^86) := by
  obtain ⟨hw,hb⟩ := row_tail hi
  exact (good_fail_of_tail merkleNodeOf rsd _ share_merkle bound (by norm_num [bound]) _ hw.shp hb).trans
    (mul_le_mul_of_nonneg_left (row_errG i hi) (by norm_num [bound]))

/-- Both budgets pay less than one unit of the fixed-point scale for the
fallback at the top. The lazy moment is left in actual oracle coordinates. -/
theorem top_moment (hS : Like S') (ends : List (List Node)) {z : ℝ} (hz : 1 ≤ z)
    (hh : z^(htShape 3).hard ≤ 2^16) (ch : RCache)
    (hf : ∀ k' i n a b, ch ((htCtx 3 0 ends).ask k' i n a b) = none) :
    V (ENNReal.ofReal z) (S' (htCtx 3 0 ends) (htShape 3) (htHeight 3)) ch ≤
      ENNReal.ofReal (Mo merkleNodeOf rsd z (shp (htShape 3)) 1 + 1 / S) := by
  obtain ⟨hc, ht⟩ := ask_ht 3 0 (by decide) (by decide) ends
  have h1 := one_ht' 3 0 ends
  have hp : Plain (htCtx 3 0 ends) := fun _ _ _ => rfl
  obtain ⟨hw,hb⟩ := row_tail (i := 3) (by decide)
  refine (V_like_of_tail _ hp _ (ok_ht 3 (by decide)).2 hc ht hw bound (by norm_num [bound]) hb h1
    (fun h => hS.good h _ _ _ hp h1 hc ht hw) (fun h => hS.hard h _ _ _ hp h1 hc ht hw)
    (fresh_of hf _ _) z hz).trans (ENNReal.ofReal_le_ofReal (add_le_add le_rfl ?_))
  have he := mul_le_mul_of_nonneg_left (row_errG 3 (by decide)) (by norm_num [bound] : 0 ≤ bound)
  have he0 : 0 ≤ bound * ((listErr 3 : ℝ) + 1 / 2^86) := by
    norm_num [bound, listErr, Match2769.Offers.matched, Match2769.Offers.exponent, Match2769.Offers.tips, Match2769.N]
  refine (mul_le_mul he hh (pow_nonneg (zero_le_one.trans hz) _) he0).trans ?_
  norm_num [bound, listErr, Match2769.Offers.matched, Match2769.Offers.exponent, Match2769.Offers.tips, Match2769.N, S]

end ShrincsGolfCandidate.S2769.Signer
