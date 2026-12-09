import ShrincsGolfCandidate.S2795.PairR1Same
/-! Round 1, relations M (same owner) and P2 (same group, other owner). -/
namespace P512S
set_option linter.unusedSectionVars false
open ShrincsGolfCandidate.M167_2832.OccFirewall (umean umean_const umean_mono umean_nonneg umean_congr umean_mul_left
  umean_mul_right umean_sum umean_prod umean_equiv umean_add)
open ShrincsGolfCandidate.M167_2832.OccDPBridge (umean_comm umean_restrict_finset)
open Finset Function
variable {I : Type} [Fintype I] [DecidableEq I] {n : ℕ}

/-- The 14 leaves outside `{l, l + 8}`. -/
def M14 (l : L16) : Finset L16 := univ.filter fun m => m ≠ l ∧ m ≠ l + 8
theorem mem14 {l m : L16} (h : m ∈ M14 l) : m ≠ l ∧ m ≠ l + 8 := (mem_filter.mp h).2
theorem sum15 (l : L16) (g : L16 → ℚ) : ∑ m ∈ univ.erase l, g m = g (l + 8) + ∑ m ∈ M14 l, g m := by
  have : univ.erase l = insert (l + 8) (M14 l) := by revert l; decide
  rw [this, sum_insert (by simp [M14])]
theorem dx_comm (l m : L16) : dx l m = dx m l := by revert l m; decide
theorem dx_inv (l m : L16) : dx l (dx l m) = m := by revert l m; decide
theorem dx14 (l m : L16) : m ∈ M14 l ↔ dx l m ∈ E14 := by revert l m; decide
theorem sym14 (l m : L16) : m ∈ M14 l ↔ l ∈ M14 m := by revert l m; decide
theorem sum14 (l : L16) (g : L16 → ℚ) : ∑ m ∈ M14 l, g (dx l m) = ∑ e ∈ E14, g e :=
  sum_nbij' (dx l) (dx l) (fun m h => (dx14 l m).mp h) (fun e h => (dx14 l _).mpr (by rwa [dx_inv])) (fun m _ => dx_inv l m) (fun e _ => dx_inv l e)
    fun _ _ => rfl

theorem mrg_nn {q : ℕ} {K1 : ℕ → ℕ → ℕ → ℚ} (k0 : ∀ a b x, 0 ≤ K1 a b x) {f : Fam} (ok : f.Ok q) {a b a' b' : ℕ} (h : a + b + a' + b' ≤ q) : 0 ≤ mrg K1 f a b a' b' :=
  sum_nonneg fun x hx => sum_nonneg fun y hy => by
    rw [mem_range] at hx hy
    have := ok.E0 x y (by omega); have := ok.e00; have := k0 a b x; have := k0 a' b' y; positivity

theorem b16_nn {q : ℕ} {γ : ℚ} (g : 0 ≤ γ) {U : Tab} (u : ∀ a b h, a + b + h ≤ q → 0 ≤ U a b h) {x H O : ℕ} (h : x + H + O ≤ q) : 0 ≤ b16 γ U x H O :=
  tri_nn (by norm_num) (by norm_num) g fun j i _ => bin_nn (by norm_num) (by norm_num) fun k _ => u _ _ _ (by omega)

theorem Fam.vu {q : ℕ} {f : Fam} (ok : f.Ok q) : 0 ≤ f.v ∧ 0 ≤ f.u := by
  have := ok.e00; have := ok.be0; have := ok.e10; unfold Fam.v Fam.u; constructor <;> positivity

theorem d1V_nn {q : ℕ} {κ : ℚ} {K1 : ℕ → ℕ → ℕ → ℚ} {W X : Tab} {fs gs : List Fam} {u : Fam → ℚ} {Φ : (I → Owner) → Owner → Owner → ℚ}
    (h : In2 q κ K1 W X fs u gs Φ) {s x z H O : ℕ} (hq : s + H + O ≤ q) (hs : x + z ≤ s) : 0 ≤ d1V K1 W X fs u s x z H O := by
  unfold d1V
  refine add_nonneg (add_nonneg (mul_nonneg ?_ ?_) (mul_nonneg ?_ ?_)) (List.sum_nonneg ?_)
  · exact b16_nn (by norm_num) h.yW.nn (by omega)
  · exact b16_nn (by norm_num) h.yW.nn (by omega)
  · exact b16_nn (by norm_num) h.yX.nn (by omega)
  · exact b16_nn (by norm_num) h.yX.nn (by omega)
  · simp only [List.mem_map]; rintro _ ⟨f, hf, rfl⟩
    obtain ⟨v0, u0⟩ := Fam.vu (h.hf f hf)
    have u1 := u0.trans (h.hu f hf).1
    have := tri_nn (n := H) (α := 1 / 16) (β := 1 / 16) (γ := (12 * u f + 2 * f.v) / 16) (F := fun j k => mrg K1 f x j z k) (by norm_num) (by norm_num)
      (by positivity) fun j k hjk => mrg_nn h.k0 (h.hf f hf) (by omega)
    positivity

theorem mean_list {α Ω : Type} [Fintype Ω] (L : List α) {F : α → Ω → ℚ} {B : α → ℚ} (h : ∀ a ∈ L, umean Ω (F a) ≤ B a) :
    umean Ω (fun r => (L.map fun a => F a r).sum) ≤ (L.map B).sum := by
  induction L with
  | nil => simp [umean]
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [umean_add]
    exact add_le_add (h a (by simp)) (ih fun b hb => h b (by simp [hb]))

/-- **Two targets of one group, different next leaves.** `f m` is the joint coverage for the leaves `l`, `m`. -/
theorem sameG {q : ℕ} (hI : Fintype.card I = q) {κ : ℚ} {K1 : ℕ → ℕ → ℕ → ℚ} {W X : Tab} {fs gs : List Fam} {u : Fam → ℚ} {Φ : (I → Owner) → Owner → Owner → ℚ}
    (h : In2 q κ K1 W X fs u gs Φ) (p : I → Own1 n) (t : Own1 n) (l : L16) {f : L16 → (I → L16) → ℚ} (f0 : ∀ m r, 0 ≤ f m r) (fD : ∀ m, Dep (c1G p t) (f m))
    {Td : ℕ → ℕ → ℚ} {T8 : Fam → ℕ → ℕ → ℚ}
    (hd : ∀ x z, x + z ≤ (c1G p t).card → ∑ m ∈ M14 l, umean (I → L16) (fun r => if hs (c1G p t) {l} r = x ∧ hs (c1G p t) {m} r = z then
      f m r * κ ^ (hs (c1G p t) {l + 8} r + hs (c1G p t) {m + 8} r) else 0) ≤ Td x z)
    (h8 : ∀ g ∈ gs, ∀ x z, x + z ≤ (c1G p t).card → umean (I → L16) (fun r => if hs (c1G p t) {l} r = x ∧ hs (c1G p t) {l + 8} r = z then
      f (l + 8) r * g.e0 ^ ((c1G p t).card - x - z) else 0) ≤ T8 g x z) :
    ∑ m ∈ univ.erase l, umean (I → L16) (fun r => f m r * Φ (fun i => nx1 (p i) (r i)) (nx1 t l) (nx1 t m)) ≤
      dmV K1 W X fs u gs Td T8 (c1G p t).card (c1L p t \ c1G p t).card (c1L p t)ᶜ.card := by
  have P := part1 hI p t
  set G := c1G p t with hG
  set H := c1L p t \ G with hH
  set O := (c1L p t)ᶜ with hO
  have c := P.card
  rw [sum15, add_comm]
  unfold dmV
  simp only [sum_add_distrib]
  refine add_le_add ?_ ?_
  · -- 14 leaves
    have one : ∀ m ∈ M14 l, umean (I → L16) (fun r => f m r * Φ (fun i => nx1 (p i) (r i)) (nx1 t l) (nx1 t m)) ≤
        ∑ x ∈ range (G.card + 1), ∑ z ∈ range (G.card - x + 1), umean (I → L16) (fun r => if hs G {l} r = x ∧ hs G {m} r = z then
          f m r * κ ^ (hs G {l + 8} r + hs G {m + 8} r) else 0) * d1V K1 W X fs u G.card x z H.card O.card := fun m hm => by
      obtain ⟨h1, h2⟩ := mem14 hm
      have wW := wPart P h.cW h.yW h1 h2 (f0 m) (fD m)
      have wX := wPart P h.cX h.yX h1 h2 (f0 m) (fD m)
      have wT := mean_list fs fun φ hφ => tPart P (T := mrg K1 φ) (fun a b c d hq => mrg_nn h.k0 (h.hf φ hφ) hq) (Fam.vu (h.hf φ hφ)).1 (Fam.vu (h.hf φ hφ)).2
        (h.hu φ hφ).1 (h.hu φ hφ).2 h1 h2 (f0 m) (fD m)
      have all := add_le_add (add_le_add wW wX) wT
      rw [← umean_add, ← umean_add] at all
      refine le_trans (umean_mono fun r => ?_) (all.trans_eq ?_)
      · have := h.d (fun i => nx1 (p i) (r i)) (nx1 t l) (nx1 t m) (fun e => by
          have := (nx_last t t m l).mp e.symm
          simp only [mem_insert, mem_singleton] at this; tauto)
        obtain ⟨a1, a2, a3, a4⟩ := state1 p t l r
        obtain ⟨b1, b2, b3, b4⟩ := state1 p t m r
        rw [a1, a2, a3, a4, b1, b2, b3, b4] at this
        refine (mul_le_mul_of_nonneg_left this (f0 m r)).trans_eq ?_
        simp only [d0B, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, mul_add]
        rw [← List.sum_map_mul_left]
      · have L : ∀ (R : List Fam) (F : Fam → ℕ → ℕ → ℚ), (R.map fun φ => ∑ x ∈ range (G.card + 1), ∑ z ∈ range (G.card - x + 1), F φ x z).sum =
            ∑ x ∈ range (G.card + 1), ∑ z ∈ range (G.card - x + 1), (R.map fun φ => F φ x z).sum := fun R F => by
          induction R with
          | nil => simp
          | cons φ R ih => simp only [List.map_cons, List.sum_cons, ih, sum_add_distrib]
        rw [L, ← sum_add_distrib, ← sum_add_distrib]
        refine sum_congr rfl fun x _ => ?_
        rw [← sum_add_distrib, ← sum_add_distrib]
        refine sum_congr rfl fun z _ => ?_
        unfold d1V
        rw [List.sum_map_mul_left, mul_add, mul_add]
    refine (sum_le_sum one).trans ?_
    rw [sum_comm]
    refine sum_le_sum fun x hx => ?_
    rw [sum_comm]
    refine sum_le_sum fun z hz => ?_
    have hx' := mem_range.mp hx
    have hz' := mem_range.mp hz
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (hd x z (by omega)) (d1V_nn h (by omega) (by omega))
  · -- the leaf `l + 8`
    have wE := mean_list gs (F := fun g r => f (l + 8) r * (g.E (hs G {l} r) (hs G {l + 8} r) * g.be ^ (hs H {l} r + hs H {l + 8} r) * g.e1 ^ (hs O {l} r + hs O {l + 8} r) *
        g.e0 ^ (q - (hs univ {l} r + hs univ {l + 8} r)))) (B := fun g => ∑ x ∈ range (G.card + 1), ∑ z ∈ range (G.card - x + 1), T8 g x z * m81 g x z H.card O.card)
      fun g hg => by
        rw [ePart P g l (fD (l + 8))]
        refine sum_le_sum fun x hx => sum_le_sum fun z hz => ?_
        have hx' := mem_range.mp hx
        have hz' := mem_range.mp hz
        have ok := h.hg g hg
        have := ok.E0 x z (by omega); have := ok.be0; have := ok.e10; have := ok.e00
        exact mul_le_mul_of_nonneg_right (h8 g hg x z (by omega)) (by unfold m81; positivity)
    refine le_trans (umean_mono fun r => ?_) (wE.trans_eq ?_)
    · have := h.m (fun i => nx1 (p i) (r i)) (nx1 t l) (nx1 t (l + 8)) ((nx_last t t l (l + 8)).mpr (by rw [p88]; simp))
        (fun e => p8 l ((nx_low t t l (l + 8)).mp e).2.symm)
      obtain ⟨a1, a2, a3, a4⟩ := state1 p t l r
      obtain ⟨b1, b2, b3, b4⟩ := state1 p t (l + 8) r
      have g1 := card_G (fun i => nx1 (p i) (r i)) (nx1 t l)
      have g2 := card_G (fun i => nx1 (p i) (r i)) (nx1 t (l + 8))
      have u1 := P.all {l} r
      have u2 := P.all {l + 8} r
      rw [g1, g2, a1, a2, a4, b1, b2, show hs univ {l} r + hs univ {l + 8} r - (hs G {l} r + hs H {l} r) - (hs G {l + 8} r + hs H {l + 8} r) =
        hs O {l} r + hs O {l + 8} r by omega] at this
      refine (mul_le_mul_of_nonneg_left this (f0 (l + 8) r)).trans_eq ?_
      unfold m1B; rw [← List.sum_map_mul_left]
    · clear wE h8 h
      induction gs with
      | nil => simp
      | cons g R ih => simp only [List.map_cons, List.sum_cons, ih, sum_add_distrib]

/-- Local laws on the full signature space. -/
theorem toG (p : I → Own1 n) (t : Own1 n) (F : (c1G p t → L16) → ℚ) : umean (I → L16) (fun r => F fun i => r i.val) = umean (c1G p t → L16) F :=
  umean_restrict_finset (c1G p t) F
theorem cG (p : I → Own1 n) (t : Own1 n) : Fintype.card (c1G p t) = (c1G p t).card := Fintype.card_coe _
theorem cGB (p : I → Own1 n) (t : Own1 n) : (c1G p t).card - s1A p t = s1B p t := rfl

/-- **Relation M.** Two targets with the same owner. `U` bounds the same next leaf (whole value or excess part). -/
theorem r1_M {q : ℕ} (hI : Fintype.card I = q) {κ κ' : ℚ} {K1 : ℕ → ℕ → ℕ → ℚ} {W X U : Tab} {fs gs : List Fam} {u : Fam → ℚ} {Φ : (I → Owner) → Owner → Owner → ℚ}
    (h : In2 q κ K1 W X fs u gs Φ) (hU : HClo q κ' U) (hM : MOK Φ U) {K2 : Tb3} {T : L16 → Tb4} {T8 : Fam → Tb4} (k2 : K2OK q κ' K2) (hT : TDOK q κ T)
    (hT8 : ∀ g ∈ gs, T8OK q g.e0 (T8 g)) (p : I → Own1 n) (t : Own1 n) :
    pairRound1 Φ p t t ≤ ∑ x ∈ range (s1A p t + s1B p t + 1), K2 (s1A p t) (s1B p t) x * b16 (14 / 16) U x (s1H p t) (q - s1A p t - s1B p t - s1H p t) +
      dmV K1 W X fs u gs (fun x z => ∑ e ∈ E14, T e (s1A p t) (s1B p t) x z) (fun g => T8 g (s1A p t) (s1B p t)) (s1A p t + s1B p t) (s1H p t)
        (q - s1A p t - s1B p t - s1H p t) := by
  have P := part1 hI p t
  have cH : (c1L p t \ c1G p t).card = s1H p t := card_sdiff_of_subset (c1G_sub p t)
  have c := P.card
  have cO : (c1L p t)ᶜ.card = q - s1A p t - s1B p t - s1H p t := by rw [card1G, cH] at c; omega
  have cq : Fintype.card (c1G p t) ≤ q := by rw [cG]; omega
  rw [round_eq]
  refine (umean_mono fun l => ?_).trans_eq (umean_const L16 _)
  rw [← add_sum_erase _ _ (mem_univ l), ← cO, ← card1G, ← cH]
  refine add_le_add ?_ (sameG hI h p t l (f := fun m => pr2 p t l m) (fun m r => pr2_nonneg p t l m r) (pr2_dep p t l) ?_ ?_)
  · refine le_trans (umean_mono fun r => ?_) ((diagZ P hU l (f := pr2 p t l l) (pr2_nonneg p t l l) (pr2_dep p t l l)).trans (sum_le_sum fun x hx => ?_))
    · have := hM (fun i => nx1 (p i) (r i)) (nx1 t l)
      obtain ⟨a1, a2, a3, _⟩ := state1 p t l r
      rw [a1, a2, a3] at this
      exact mul_le_mul_of_nonneg_left this (pr2_nonneg p t l l r)
    · have hx' := mem_range.mp hx
      refine mul_le_mul_of_nonneg_right ?_ (b16_nn (by norm_num) hU.nn (by omega))
      have := k2 (c1G p t) (own1 p t) l x cq (by rw [cG]; omega)
      rw [← toG, card_own1, cG, cGB] at this
      simpa only [pr2_eq, hs_in] using this
  · intro x z hxz
    rw [← sum14 l fun e => T e (s1A p t) (s1B p t) x z]
    refine sum_le_sum fun m hm => ?_
    have := hT (c1G p t) (own1 p t) l m x z (mem14 hm).1 (mem14 hm).2 cq (by rw [cG]; omega)
    rw [← toG, card_own1, cG, cGB] at this
    simpa only [pr2_eq, hs_in] using this
  · intro g hg x z hxz
    have := hT8 g hg (c1G p t) (own1 p t) l x z cq (by rw [cG]; omega)
    rw [← toG, card_own1, cG, cGB] at this
    simpa only [pr2_eq, hs_in] using this

/-- **Tool T3**, for a set of leaves at once. -/
theorem roots {Ω : Type} [Fintype Ω] (M : Finset L16) {c F F' : L16 → Ω → ℚ} (c0 : ∀ m r, 0 ≤ c m r) {P P' w : ℚ} (w0 : 0 ≤ w)
    (h1 : ∑ m ∈ M, umean Ω (fun r => c m r * F m r ^ 2) ≤ P) (h2 : ∑ m ∈ M, umean Ω (fun r => c m r * F' m r ^ 2) ≤ P') (h : P * P' ≤ w ^ 2) :
    ∑ m ∈ M, umean Ω (fun r => c m r * (F m r * F' m r)) ≤ w := by
  refine abs_le_of_sq_le_sq' ?_ w0 |>.2
  have N0 : (0 : ℚ) ≤ (Fintype.card Ω : ℚ) := by positivity
  have toS : ∀ f : L16 → Ω → ℚ, ∑ m ∈ M, umean Ω (f m) = ∑ z ∈ M ×ˢ (univ : Finset Ω), f z.1 z.2 / (Fintype.card Ω : ℚ) := fun f => by
    rw [sum_product]; exact sum_congr rfl fun m _ => by unfold umean; rw [sum_div]
  have n2 : 0 ≤ ∑ m ∈ M, umean Ω (fun r => c m r * F' m r ^ 2) := sum_nonneg fun m _ => umean_nonneg fun r => mul_nonneg (c0 m r) (sq_nonneg _)
  have n1 : 0 ≤ ∑ m ∈ M, umean Ω (fun r => c m r * F m r ^ 2) := sum_nonneg fun m _ => umean_nonneg fun r => mul_nonneg (c0 m r) (sq_nonneg _)
  refine le_trans ?_ ((mul_le_mul h1 h2 n2 (n1.trans h1)).trans h)
  rw [toS, toS fun m r => c m r * F m r ^ 2, toS fun m r => c m r * F' m r ^ 2]
  exact sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun z _ => div_nonneg (mul_nonneg (c0 _ _) (sq_nonneg _)) N0)
    (fun z _ => div_nonneg (mul_nonneg (c0 _ _) (sq_nonneg _)) N0) fun z _ => le_of_eq (by ring)

theorem pr1_J {q : ℕ} {κ : ℚ} {J : Tb4} (hJ : J1OK q κ J) (p : I → Own1 n) {t t' : Own1 n} (eG : c1G p t' = c1G p t) (hne : t ≠ t') (l : L16) {x : ℕ}
    (hq : (c1G p t).card ≤ q) (hx : x ≤ (c1G p t).card) :
    umean (I → L16) (fun r => if hs (c1G p t) {l} r = x then pr1 p t l r * pr1 p t' l r * κ ^ hs (c1G p t) {l + 8} r else 0) ≤
      J (s1A p t) (s1A p t') ((c1G p t).card - s1A p t - s1A p t') x := by
  classical
  have gen : ∀ S : Finset I, S = c1G p t' → ∃ M' : Finset S, M'.card = s1A p t' ∧ (∀ i, i ∈ M' ↔ p i.val = t') ∧ ∀ r : I → L16, pr1 p t' l r = pz M' l fun i : S => r i.val := by
    rintro S rfl
    exact ⟨own1 p t', card_own1 p t', fun i => by simp [own1], fun r => pr1_eq p t' l r⟩
  obtain ⟨M', cM, mM, eM⟩ := gen _ eG.symm
  have dM : Disjoint (own1 p t) M' := by
    rw [disjoint_left]; intro i h1 h2
    rw [mM] at h2
    simp only [own1, mem_filter, mem_univ, true_and] at h1
    exact hne (h1.symm.trans h2)
  have := hJ (c1G p t) (own1 p t) M' l x dM (by rw [cG]; exact hq) (by rw [cG]; exact hx)
  rw [← toG, card_own1, cG, cM] at this
  simpa only [pr1_eq p t, eM, hs_in] using this

/-- **Relation P2.** Two targets of one group with different owners. -/
theorem r1_P2 {q : ℕ} (hI : Fintype.card I = q) {κ κ' : ℚ} {K1 : ℕ → ℕ → ℕ → ℚ} {W X U : Tab} {fs gs : List Fam} {u : Fam → ℚ} {Φ : (I → Owner) → Owner → Owner → ℚ}
    (h : In2 q κ K1 W X fs u gs Φ) (hU : HClo q κ' U) (hM : MOK Φ U) {J : Tb4} {S : L16 → Tb4} {S8 : Fam → Tb4} {w : ℕ → Tb4} {w8 : Fam → ℕ → Tb4}
    (hJ : J1OK q κ' J) (hS : SDOK q κ S) (hS8 : ∀ g ∈ gs, S8OK q g.e0 (S8 g)) (hw : Rt q (fun a b x z => ∑ e ∈ E14, S e a b x z) w)
    (hw8 : ∀ g ∈ gs, Rt q (S8 g) (w8 g)) (p : I → Own1 n) (t t' : Own1 n) (hg : t.1.val % 2 = t'.1.val % 2 ∧ t.2 = t'.2) (hne : t ≠ t') {c : ℕ}
    (hc : (c1G p t).card - s1A p t - s1A p t' = c) :
    s1A p t + s1A p t' + c = (c1G p t).card ∧
    pairRound1 Φ p t t' ≤ ∑ x ∈ range (s1A p t + s1A p t' + c + 1), J (s1A p t) (s1A p t') c x * b16 (14 / 16) U x (s1H p t) (q - (s1A p t + s1A p t' + c) - s1H p t) +
      dmV K1 W X fs u gs (w (s1A p t) (s1A p t') c) (fun g => w8 g (s1A p t) (s1A p t') c) (s1A p t + s1A p t' + c) (s1H p t)
        (q - (s1A p t + s1A p t' + c) - s1H p t) := by
  have eG : c1G p t' = c1G p t := by ext i; rw [m1G, m1G, hg.1, hg.2]
  have P := part1 hI p t
  have cH : (c1L p t \ c1G p t).card = s1H p t := card_sdiff_of_subset (c1G_sub p t)
  have aa : s1A p t + s1A p t' ≤ (c1G p t).card := by
    unfold s1A
    rw [← card_union_of_disjoint]
    · exact card_le_card (union_subset (c1A_sub p t) (eG ▸ c1A_sub p t'))
    · rw [disjoint_left]; intro i; rw [m1A, m1A]; intro h1 h2; exact hne (h1.symm.trans h2)
  have hs' : s1A p t + s1A p t' + c = (c1G p t).card := by omega
  refine ⟨hs', ?_⟩
  have cP := P.card
  have cO : (c1L p t)ᶜ.card = q - (c1G p t).card - s1H p t := by rw [cH] at cP; omega
  have cq : (c1G p t).card ≤ q := by omega
  have b1 : s1B p t = s1A p t' + c := by have := card1G p t; omega
  have b2 : s1B p t' = s1A p t + c := by have := card1G p t'; rw [eG] at this; omega
  have en : ∀ m, nx1 t' m = nx1 t m := fun m => (nx_eq t' t m m).mpr ⟨⟨hg.1.symm, hg.2.symm⟩, rfl⟩
  -- second moments on the full space
  have T14 : ∀ (t : Own1 n), (c1G p t).card ≤ q → ∀ l m, m ∈ M14 l → ∀ x z, x + z ≤ (c1G p t).card → umean (I → L16) (fun r => if hs (c1G p t) {l} r = x ∧ hs (c1G p t) {m} r = z then
      pr1 p t l r ^ 2 * κ ^ (hs (c1G p t) {l + 8} r + hs (c1G p t) {m + 8} r) else 0) ≤ S (dx l m) (s1A p t) (s1B p t) x z := fun t cq l m hm x z hxz => by
    have := hS (c1G p t) (own1 p t) l m x z (mem14 hm).1 (mem14 hm).2 (by rw [cG]; exact cq) (by rw [cG]; omega)
    rw [← toG, card_own1, cG, cGB] at this
    simpa only [pr1_eq, hs_in] using this
  have T8 : ∀ g ∈ gs, ∀ (t : Own1 n), (c1G p t).card ≤ q → ∀ l, ∀ x z, x + z ≤ (c1G p t).card → umean (I → L16) (fun r => if hs (c1G p t) {l} r = x ∧ hs (c1G p t) {l + 8} r = z then
      pr1 p t l r ^ 2 * g.e0 ^ ((c1G p t).card - x - z) else 0) ≤ S8 g (s1A p t) (s1B p t) x z := fun g hgs t cq l x z hxz => by
    have := hS8 g hgs (c1G p t) (own1 p t) l x z (by rw [cG]; exact cq) (by rw [cG]; omega)
    rw [← toG, card_own1, cG, cGB] at this
    simpa only [pr1_eq, hs_in] using this
  rw [round_eq]
  refine (umean_mono fun l => ?_).trans_eq (umean_const L16 _)
  simp only [pr1_pair p hne, en]
  rw [← add_sum_erase _ _ (mem_univ l), hs', ← cO, ← cH]
  have fD : ∀ m, Dep (c1G p t) fun r => pr1 p t l r * pr1 p t' m r := fun m => by
    have d1 := pr1_dep p t l
    have d2 := pr1_dep p t' m
    rw [eG] at d2
    have := d1.mul d2
    rwa [union_self] at this
  have f0 : ∀ m r, 0 ≤ pr1 p t l r * pr1 p t' m r := fun m r => mul_nonneg (pr1_nonneg _ _ _ _) (pr1_nonneg _ _ _ _)
  refine add_le_add ?_ (sameG hI h p t l f0 fD ?_ ?_)
  · refine le_trans (umean_mono fun r => ?_) ((diagZ P hU l (f0 l) (fD l)).trans (sum_le_sum fun x hx => ?_))
    · have := hM (fun i => nx1 (p i) (r i)) (nx1 t l)
      obtain ⟨a1, a2, a3, _⟩ := state1 p t l r
      rw [a1, a2, a3] at this
      exact mul_le_mul_of_nonneg_left this (f0 l r)
    · have hx' := mem_range.mp hx
      refine mul_le_mul_of_nonneg_right ?_ (b16_nn (by norm_num) hU.nn (by omega))
      have := pr1_J hJ p eG hne l cq (x := x) (by omega)
      rwa [hc] at this
  · intro x z hxz
    obtain ⟨w0, w1⟩ := hw (s1A p t) (s1A p t') c x z (by omega) (by omega)
    have k0 : 0 ≤ κ := zero_le_one.trans h.cW.k1
    have R := roots (Ω := I → L16) (M14 l) (c := fun m r => if hs (c1G p t) {l} r = x ∧ hs (c1G p t) {m} r = z then κ ^ (hs (c1G p t) {l + 8} r + hs (c1G p t) {m + 8} r) else 0)
      (F := fun _ => pr1 p t l) (F' := fun m => pr1 p t' m) (fun m r => by split_ifs <;> positivity) w0
      (P := ∑ e ∈ E14, S e (s1A p t) (s1A p t' + c) x z) (P' := ∑ e ∈ E14, S e (s1A p t') (s1A p t + c) z x) ?_ ?_ w1
    · refine le_trans (le_of_eq (sum_congr rfl fun m _ => umean_congr fun r => ?_)) R
      split_ifs <;> ring
    · rw [← sum14 l fun e => S e (s1A p t) (s1A p t' + c) x z, ← b1]
      refine sum_le_sum fun m hm => le_trans (le_of_eq (umean_congr fun r => ?_)) (T14 t cq l m hm x z hxz)
      split_ifs <;> ring
    · rw [← sum14 l fun e => S e (s1A p t') (s1A p t + c) z x, ← b2]
      refine sum_le_sum fun m hm => ?_
      have hm' : l ∈ M14 m := (sym14 l m).mp hm
      have := T14 t' (by rw [eG]; exact cq) m l hm' z x (by rw [eG]; omega)
      rw [dx_comm m l, eG] at this
      refine le_trans (le_of_eq (umean_congr fun r => ?_)) this
      rw [if_congr and_comm rfl rfl, add_comm (hs (c1G p t) {l + 8} r)]
      split_ifs <;> ring
  · intro g hgs x z hxz
    obtain ⟨w0, w1⟩ := hw8 g hgs (s1A p t) (s1A p t') c x z (by omega) (by omega)
    have e0 := (h.hg g hgs).e00
    have R := roots (Ω := I → L16) {l + 8} (c := fun m r => if hs (c1G p t) {l} r = x ∧ hs (c1G p t) {m} r = z then g.e0 ^ ((c1G p t).card - x - z) else 0)
      (F := fun _ => pr1 p t l) (F' := fun m => pr1 p t' m) (fun m r => by split_ifs <;> positivity) w0
      (P := S8 g (s1A p t) (s1A p t' + c) x z) (P' := S8 g (s1A p t') (s1A p t + c) z x) ?_ ?_ w1
    · rw [sum_singleton] at R
      refine le_trans (le_of_eq (umean_congr fun r => ?_)) R
      split_ifs <;> ring
    · rw [sum_singleton, ← b1]
      refine le_trans (le_of_eq (umean_congr fun r => ?_)) (T8 g hgs t cq l x z hxz)
      split_ifs <;> ring
    · rw [sum_singleton, ← b2]
      have := T8 g hgs t' (by rw [eG]; exact cq) (l + 8) z x (by rw [eG]; omega)
      rw [eG, p88, show (c1G p t).card - z - x = (c1G p t).card - x - z by omega] at this
      refine le_trans (le_of_eq (umean_congr fun r => ?_)) this
      rw [if_congr and_comm rfl rfl]
      split_ifs <;> ring
end P512S
