import ShrincsGolfCandidate.Match.UnsentTab4
import ShrincsGolfCandidate.Match.SignerCaps

/-!
# Cost of the real search (`CostSearch.lean`)

`cost_ht3`, `cost_fts`, `cost_key`: moment of the calls of a first search of the top tree (signing and keygen rate) and of a few-time top, in whole calls, for `searchM` and any search
`Like` it. Both phases and the hard caps are included. Tables: `UnsentTab4.lean`. Trees 0 to 2: `UnsentTab2.lean`.
-/

namespace ShrincsGolfCandidate.S2769.Signer

open ShrincsGolf OracleComp OracleSpec OracleComp.EvalDist
open ShrincsGolfCandidate.S2769 ShrincsGolfCandidate.S2769.Scheme
open ShrincsGolfCandidate.S2795.Scheme (hQuery compBlocks compBlocks_bind compBlocks_pure)
open ShrincsGolfCandidate.S2795.Budgets
open ShrincsGolfCandidate.Match (Shp Goodn lzy errF errG Mo pT pE pr_nonneg good_fail total_moment BalAt)
open ShrincsGolfCandidate.Match.Shp (Inp Orc)
open ShrincsGolfCandidate.Match.Cost (S S_pos rate pwL pwL_le)
open Next62.Cost (F L Fk Lk kind root_ok)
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
theorem V_like_le (p : OracleComp HashSpec α) {t : Tr} {k : Nat} (ht : 0 < t.hard) (hc : AskInjAt c t k 0) (hf : Fits t k) (hw : WFt t) (hb : Bits t) (h1 : One c)
    (hg : ∀ h : Hash, Gd h c t k 0 → compBlocks h p ≤ compBlocks h (searchM c t k)) (hh : ∀ h : Hash, compBlocks h p ≤ t.hard) {c0 : RCache}
    (h0 : Fresh c t k c0) (z : ℝ) (hz : 1 ≤ z) :
    V (ENNReal.ofReal z) p c0 ≤ ENNReal.ofReal (Mo merkleNodeOf rsd z (shp t) 1 + errG (1 / 2 ^ 126) (shp t) * z ^ t.hard) := by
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
      · refine le_min ((hg h ((Gd_iff h c t k 0).2 g)).trans ?_) (hh h)
        rw [blocks_search2 c h1]
        exact (search2_lazy h c b n tl tr k hw g).le
      · exact hh h
    unfold V
    rw [ev_run (countBlocks p) Q Finset.subset_union_left c0 fun r => ENNReal.ofReal z ^ r.2]
    refine le_trans (expectedValue_mono _ fun g => ?_) ((ev_orc c hc hf h0 Q (fun x => Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ x)))
      (fun o => z ^ N o) fun o => by positivity).le.trans (ENNReal.ofReal_le_ofReal ?_))
    · rw [evalWithAnswerFn_countBlocks, ← ENNReal.ofReal_pow z0]
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_right₀ hz (hN _))
    · refine (total_moment merkleNodeOf rsd z hz (shp t) t.hard N (fun o ho => ?_) fun o => ?_).trans (add_le_add_right (mul_le_mul_of_nonneg_right
        (good_fail merkleNodeOf rsd (1 / 2 ^ 126) share_merkle (shp t) hw.shp hb.bal) (by positivity)) _)
      · simp only [N, if_pos ho]; exact min_le_left _ _
      · simp only [N]; split_ifs; exacts [min_le_right _ _, le_rfl]

end

/-- **What a search must satisfy**: at most the calls of `searchM` on a good table, and never more than `Tr.hard`. Only for trees whose calls differ. -/
structure Like (S : Ctx → Tr → Nat → OracleComp HashSpec (Option (VT × VT))) : Prop where
  good : ∀ (h : Hash) (c : Ctx) (t : Tr) (k : Nat), One c → AskInjAt c t k 0 → Fits t k → WFt t → Gd h c t k 0 → compBlocks h (S c t k) ≤ compBlocks h (searchM c t k)
  hard : ∀ (h : Hash) (c : Ctx) (t : Tr) (k : Nat), One c → AskInjAt c t k 0 → Fits t k → WFt t → compBlocks h (S c t k) ≤ t.hard

theorem like_searchM : Like searchM := ⟨fun _ _ _ _ _ _ _ _ _ => le_rfl, fun h c t k h1 _ _ _ => blocks_search2_le c h1 h t k⟩

/-- `Bud.SearchCostS`, stated here so that this file does not need the budget files. -/
def Pays (S : Ctx → Tr → Nat → OracleComp HashSpec (Option (VT × VT))) (z : ℝ≥0∞) (c : Ctx) (t : Tr) (k x : Nat) : Prop :=
  ∀ ch, (∀ k' i n a b, ch (c.ask k' i n a b) = none) → V z (S c t k) ch ≤ z ^ x

variable {S' : Ctx → Tr → Nat → OracleComp HashSpec (Option (VT × VT))}

/-- From a bound `R` for the lazy phase to whole calls. -/
theorem cost_of (hS : Like S') {c : Ctx} {t : Tr} {k x Q R a : Nat} {z : ℝ} (ht : 0 < t.hard) (hc : AskInjAt c t k 0) (hf : Fits t k) (hw : WFt t) (hb : Bits t) (h1 : One c)
    (hz : 1 ≤ z) (hQ : z ^ Q = 2 ^ 16) (hh : t.hard ≤ Q) (hs : sqs (shp t) ≤ 2 ^ 40) (he : errF (1 / 2 ^ 126) (shp t) ≤ 1 / 2 ^ 100)
    (hR : Mo merkleNodeOf rsd z (shp t) 1 ≤ R / S) (ha : a ≤ z * S) (hx : x < 2 ^ 15) (hn : Nat.ble (R + 1) (pwL a 15 x) = true) :
    Pays S' (ENNReal.ofReal z) c t k x := by
  intro ch hch
  have s := S_pos
  refine (V_like_le c _ ht hc hf hw hb h1 (fun h => hS.good h c t k h1 hc hf hw) (fun h => hS.hard h c t k h1 hc hf hw) (fresh_of hch t k) z hz).trans ?_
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

/-! ### The searches of the top tree and of the few-time tops -/

/-- Left and right part of a whole tree. -/
def lft : Tr → Tr | .tip r => .tip r | .join _ _ l _ => l
def rgt : Tr → Tr | .tip r => .tip r | .join _ _ _ r => r

/-- Shape of the root, kinds of the two nodes below it, sizes. -/
def top (L : List ShrincsGolfCandidate.Match.Cost.Rl) (b i j C : Nat) (t : Tr) : Bool :=
  (match t with | .join b' _ _ _ => b' == b | _ => false) && kind L (shp (lft t)) == some i && kind L (shp (rgt t)) == some j &&
    (shp (lft t)).cap == (shp (rgt t)).cap && Nat.ble (shp (lft t)).cap C && Nat.ble t.hard 395263 && Nat.ble (sqs (shp t)) (2 ^ 40)

theorem top_ok {L : List ShrincsGolfCandidate.Match.Cost.Rl} {b i j C : Nat} {t : Tr} (h : top L b i j C t = true) : ∃ n l r, t = .join b n l r ∧
    kind L (shp l) = some i ∧ kind L (shp r) = some j ∧ (shp l).cap = (shp r).cap ∧ (shp l).cap ≤ C ∧ t.hard ≤ 395263 ∧ sqs (shp t) ≤ 2 ^ 40 := by
  cases t with
  | tip r => simp [top] at h
  | join b' n l r =>
    simp only [top, lft, rgt, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨rfl, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩ := h
    exact ⟨n, l, r, rfl, h1, h2, h3, Nat.le_of_ble_eq_true h4, Nat.le_of_ble_eq_true h5, Nat.le_of_ble_eq_true h6⟩

theorem tops : top L 19 26 32 7183 (htShape 3) = true ∧ top L 19 34 34 7991 (ftsShape 4) = true ∧ top L 19 36 36 7991 (ftsShape 5) = true ∧
    top L 19 38 38 7991 (ftsShape 6) = true ∧ top Lk 19 7 13 7183 (htShape 3) = true := by decide +kernel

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

theorem lazy_sign {t : Tr} {b i j C R : Nat} (h : top L b i j C t = true) (hb : Bits t)
    (hr : ShrincsGolfCandidate.Match.Cost.rt 18446798701602677395 b C (F i) (F j) R = true) : Mo merkleNodeOf rsd (zR 3744996) (shp t) 1 ≤ R / S := by
  obtain ⟨n, l, r, rfl, h1, h2, h3, h4, -, -⟩ := top_ok h
  exact root_ok (zR_one _) zS_rate.1 F rfl (Next62.Cost.F_tb (zR_one _) zS_rate.1) L
    (Next62.Cost.L_ok (zR_one _) zS_rate.1) hb.bal h1 h2 h3 h4 hr

theorem lazy_key {t : Tr} {b i j C R : Nat} (h : top Lk b i j C t = true) (hb : Bits t)
    (hr : ShrincsGolfCandidate.Match.Cost.rt 18447261662779191468 b C (Fk i) (Fk j) R = true) : Mo merkleNodeOf rsd (zR 395263) (shp t) 1 ≤ R / S := by
  obtain ⟨n, l, r, rfl, h1, h2, h3, h4, -, -⟩ := top_ok h
  exact root_ok (zR_one _) zK_rate.1 Fk rfl (Next62.Cost.Fk_tb (zR_one _) zK_rate.1) Lk
    (Next62.Cost.Lk_ok (zR_one _) zK_rate.1) hb.bal h1 h2 h3 h4 hr

theorem sign_one (hS : Like S') {c : Ctx} {t : Tr} {k x b i j C R : Nat} (h : top L b i j C t = true) (ht : 0 < t.hard) (hc : AskInjAt c t k 0 ∧ Fits t k) (hw : WFt t)
    (hb : Bits t) (h1 : One c) (he : errF (1 / 2 ^ 126) (shp t) ≤ 1 / 2 ^ 100)
    (hr : ShrincsGolfCandidate.Match.Cost.rt 18446798701602677395 b C (F i) (F j) R = true) (hx : x < 2 ^ 15)
    (hn : Nat.ble (R + 1) (pwL 18446798701602677371 15 x) = true) : Pays S' (ENNReal.ofReal (zR 3744996)) c t k x := by
  obtain ⟨-, -, -, -, -, -, -, -, h5, h6⟩ := top_ok h
  exact cost_of hS ht hc.1 hc.2 hw hb h1 (zR_one _) (zR_pow (by norm_num)) (h5.trans (by norm_num)) h6 he (lazy_sign h hb hr) zS_rate.2 hx hn

theorem weak {x : ℝ} {n : Nat} (h : x ≤ 1 / 2 ^ n) (hn : 100 ≤ n) : x ≤ 1 / 2 ^ 100 :=
  h.trans (one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hn))

theorem one_ht' (l tree : Nat) (nds : List Node) : One (htCtx l tree nds) := fun _ _ _ _ _ => rfl
theorem one_fts' (pos : Nat) (tops : List (Node × Node)) : One (ftsCtx pos tops) := fun k i n a b => by
  unfold ftsCtx; dsimp only; split_ifs <;> rfl

open Next62.Cost in
/-- **The top tree.** -/
theorem cost_ht3 (hS : Like S') (nds : List Node) : Pays S' (ENNReal.ofReal (zR 3744996)) (htCtx 3 0 nds) (htShape 3) (htHeight 3) ((htN 3 - 2) + 8656) := by
  obtain ⟨_, f2, f3, _⟩ := okb_sound (ok_ht 3 (by norm_num)).1
  exact sign_one hS tops.1 (ok_ht 3 (by norm_num)).2 (ask_ht 3 0 (by norm_num) (by norm_num) nds) f2 f3 (one_ht' _ _ _) (weak err_ht3 (by norm_num)) r0 (by decide) e0

open Next62.Cost in
/-- **A few-time top.** -/
theorem cost_fts (hS : Like S') (s : Nat) (hs : s < 3) (pos : Nat) (tps : List (Node × Node)) :
    Pays S' (ENNReal.ofReal (zR 3744996)) (ftsCtx pos tps) (ftsShape (4 + s)) (4 + s) ((2 * 2 ^ (4 + s) - 2) + [8600, 10188, 11655].getD s 0) := by
  obtain ⟨-, p4, p5, p6, -⟩ := tops
  obtain ⟨_, f2, f3, _⟩ := okb_sound (ok_fts (4 + s) (by omega) (by omega)).1
  have g := ask_fts pos (4 + s) (by omega) (by omega) tps
  have o := (ok_fts (4 + s) (by omega) (by omega)).2
  interval_cases s
  · exact sign_one hS p4 o g f2 f3 (one_fts' _ _) (weak err_fts4 (by norm_num)) r1 (by decide) e1
  · exact sign_one hS p5 o g f2 f3 (one_fts' _ _) (weak err_fts5 (by norm_num)) r2 (by decide) e2
  · exact sign_one hS p6 o g f2 f3 (one_fts' _ _) (weak err_fts6 (by norm_num)) r3 (by decide) e3

open Next62.Cost in
/-- **The top tree in keygen.** -/
theorem cost_key (hS : Like S') (nds : List Node) : Pays S' (ENNReal.ofReal (zR 395263)) (htCtx 3 0 nds) (htShape 3) (htHeight 3) ((htN 3 - 2) + 8677) := by
  obtain ⟨_, f2, f3, _⟩ := okb_sound (ok_ht 3 (by norm_num)).1
  obtain ⟨-, -, -, -, p⟩ := tops
  have g := ask_ht 3 0 (by norm_num) (by norm_num) nds
  obtain ⟨-, -, -, -, -, -, -, -, h5, h6⟩ := top_ok p
  exact cost_of hS (ok_ht 3 (by norm_num)).2 g.1 g.2 f2 f3 (one_ht' _ _ _) (zR_one _) (zR_pow (by norm_num)) h5 h6 (weak err_ht3 (by norm_num))
    (lazy_key p f3 rk0) zK_rate.2 (by decide) ek0

end ShrincsGolfCandidate.S2769.Signer
