import ShrincsGolfCandidate.S2795.PairR1M
/-! Round 1, relations H (same `x mod 4`, other group) and D (other `x mod 4`). -/
namespace P512S
set_option linter.unusedSectionVars false
open ShrincsGolfCandidate.M167_2832.OccFirewall (umean umean_const umean_mono umean_nonneg umean_congr umean_mul_left
  umean_mul_right umean_sum umean_prod umean_equiv umean_add)
open ShrincsGolfCandidate.M167_2832.OccDPBridge (umean_comm umean_restrict_finset)
open Finset Function
variable {I : Type} [Fintype I] [DecidableEq I] {n : ℕ}

/-! ### More signatures outside, larger mean -/
theorem bin_mono {β γ : ℚ} (b : 0 ≤ β) (c : 0 ≤ γ) {F G : ℕ → ℚ} {N : ℕ} (h : ∀ i ≤ N, F i ≤ G i) : bin N β γ F ≤ bin N β γ G :=
  sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h i (Nat.lt_succ_iff.mp (mem_range.mp hi))) (by positivity)) (by positivity)
theorem bin_le {β γ : ℚ} (b : 0 ≤ β) (c : 0 ≤ γ) (s : β + γ = 1) {F : ℕ → ℚ} {N N' : ℕ} (hN : N ≤ N') (h : ∀ i, i + 1 ≤ N' → F i ≤ F (i + 1)) :
    bin N β γ F ≤ bin N' β γ F := by
  induction N', hN using Nat.le_induction with
  | base => exact le_rfl
  | succ N' _ ih =>
    refine (ih fun i hi => h i (by omega)).trans ?_
    rw [bin_succ]
    have := mul_le_mul_of_nonneg_left (bin_mono b c (N := N') (F := F) (G := fun i => F (i + 1)) fun i hi => h i (by omega)) b
    calc _ = β * bin N' β γ F + γ * bin N' β γ F := by rw [← add_mul, s, one_mul]
      _ ≤ _ := by linarith
theorem b16_mono {q : ℕ} {γ : ℚ} (g : 0 ≤ γ) {Y : Tab} (hY : YOk q Y) {x H O O' : ℕ} (h : O ≤ O') (hq : x + H + O' ≤ q) : b16 γ Y x H O ≤ b16 γ Y x H O' := by
  unfold b16 tri
  refine sum_le_sum fun j hj => mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (bin_mono (by norm_num) g fun i hi => ?_) (by positivity)) (by positivity)
  have := mem_range.mp hj
  exact bin_le (by norm_num) (by norm_num) (by norm_num) h fun k hk => hY.mh _ _ _ (by omega)

/-! ### Local laws -/
theorem pr1_KW {q : ℕ} {y z : ℚ} {K : Tb3} (hK : KWOK q y z K) (p : I → Own1 n) (t : Own1 n) (l : L16) (cq : (c1G p t).card ≤ q) {x : ℕ} (hx : x ≤ (c1G p t).card) :
    umean (I → L16) (fun r => if hs (c1G p t) {l} r = x then pr1 p t l r * (y ^ hs (c1G p t) {l + 8} r * z ^ ((c1G p t).card - hs (c1G p t) {l} r - hs (c1G p t) {l + 8} r)) else 0) ≤
      K (s1A p t) (s1B p t) x := by
  have := hK (c1G p t) (own1 p t) l x (by rw [cG]; exact cq) (by rw [cG]; exact hx)
  rw [← toG, card_own1, cG, cGB] at this
  refine le_trans (le_of_eq (umean_congr fun r => ?_)) this
  simp only [pr1_eq, hs_in]
  split_ifs with h
  · rw [h]
  · rfl
theorem pr1_KP {q : ℕ} {kh kb : ℚ} {K : L16 → Tb3} (hK : KPOK q kh kb K) (p : I → Own1 n) (t : Own1 n) {l m : L16} (hm : m ∈ M14 l) (cq : (c1G p t).card ≤ q) {x : ℕ}
    (hx : x ≤ (c1G p t).card) : umean (I → L16) (fun r => if hs (c1G p t) {l} r = x then
      pr1 p t l r * (kh ^ (hs (c1G p t) {l + 8} r + hs (c1G p t) {m + 8} r) * kb ^ hs (c1G p t) {m} r) else 0) ≤ K (dx l m) (s1A p t) (s1B p t) x := by
  have := hK (c1G p t) (own1 p t) l m x (mem14 hm).1 (mem14 hm).2 (by rw [cG]; exact cq) (by rw [cG]; exact hx)
  rw [← toG, card_own1, cG, cGB] at this
  simpa only [pr1_eq, hs_in] using this

/-- **Two groups, exponential bound.** `R` is the weight of all other signatures. -/
theorem expG {q : ℕ} {G G' T : Finset I} (dG : Disjoint G G') (d : Disjoint (G ∪ G') T) (l m : L16) {c c' R : (I → L16) → ℚ} (hc : Dep G c) (hc' : Dep G' c')
    (c0' : ∀ r, 0 ≤ c' r) (c0 : ∀ r, 0 ≤ c r) (hR : Dep T R) (R0 : ∀ r, 0 ≤ R r) {E : ℕ → ℕ → ℚ} (E0 : ∀ x z, x + z ≤ q → 0 ≤ E x z) (hq : G.card + G'.card ≤ q) {K K' : ℕ → ℚ}
    (k : ∀ x ≤ G.card, umean (I → L16) (fun r => if hs G {l} r = x then c r else 0) ≤ K x)
    (k' : ∀ x ≤ G'.card, umean (I → L16) (fun r => if hs G' {m} r = x then c' r else 0) ≤ K' x) :
    umean (I → L16) (fun r => c r * c' r * (E (hs G {l} r) (hs G' {m} r) * R r)) ≤
      (∑ x ∈ range (G.card + 1), ∑ z ∈ range (G'.card + 1), K x * K' z * E x z) * umean (I → L16) R := by
  rw [splitG dG d l m hc hc' (R := fun x z r => E x z * R r) fun x z => hR.comp fun a => E x z * a, sum_mul]
  refine sum_le_sum fun x hx => ?_
  rw [sum_mul]
  refine sum_le_sum fun z hz => ?_
  have hx' := mem_range.mp hx
  have hz' := mem_range.mp hz
  have n1 : 0 ≤ umean (I → L16) (fun r => if hs G {l} r = x then c r else 0) := umean_nonneg fun r => by have := c0 r; split_ifs <;> positivity
  have n2 : 0 ≤ umean (I → L16) (fun r => if hs G' {m} r = z then c' r else 0) := umean_nonneg fun r => by have := c0' r; split_ifs <;> positivity
  rw [umean_mul_left, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (mul_le_mul (k x (by omega)) (k' z (by omega)) n2 (n1.trans (k x (by omega)))) (E0 x z (by omega)))
    (umean_nonneg R0)

/-- **Two groups, product bound.** `A x`, `A' z` bound the two factors of the mean of `R x z`. -/
theorem prodG {G G' T : Finset I} (dG : Disjoint G G') (d : Disjoint (G ∪ G') T) (l m : L16) {c c' : (I → L16) → ℚ} (hc : Dep G c) (hc' : Dep G' c')
    (c0 : ∀ r, 0 ≤ c r) (c0' : ∀ r, 0 ≤ c' r) {R : ℕ → ℕ → (I → L16) → ℚ} (hR : ∀ x z, Dep T (R x z)) {A A' : ℕ → ℚ} (a0 : ∀ x ≤ G.card, 0 ≤ A x) (a0' : ∀ x ≤ G'.card, 0 ≤ A' x)
    (hA : ∀ x ≤ G.card, ∀ z ≤ G'.card, umean (I → L16) (R x z) ≤ A x * A' z) {K K' : ℕ → ℚ}
    (k : ∀ x ≤ G.card, umean (I → L16) (fun r => if hs G {l} r = x then c r else 0) ≤ K x)
    (k' : ∀ x ≤ G'.card, umean (I → L16) (fun r => if hs G' {m} r = x then c' r else 0) ≤ K' x) :
    umean (I → L16) (fun r => c r * c' r * R (hs G {l} r) (hs G' {m} r) r) ≤
      (∑ x ∈ range (G.card + 1), K x * A x) * ∑ z ∈ range (G'.card + 1), K' z * A' z := by
  rw [splitG dG d l m hc hc' hR, sum_mul_sum]
  refine sum_le_sum fun x hx => sum_le_sum fun z hz => ?_
  have hx' := Nat.lt_succ_iff.mp (mem_range.mp hx)
  have hz' := Nat.lt_succ_iff.mp (mem_range.mp hz)
  have n1 : 0 ≤ umean (I → L16) (fun r => if hs G {l} r = x then c r else 0) := umean_nonneg fun r => by have := c0 r; split_ifs <;> positivity
  have n2 : 0 ≤ umean (I → L16) (fun r => if hs G' {m} r = z then c' r else 0) := umean_nonneg fun r => by have := c0' r; split_ifs <;> positivity
  have a1 := a0 x hx'
  have a2 := a0' z hz'
  refine (mul_le_mul_of_nonneg_left (hA x hx' z hz') (mul_nonneg n1 n2)).trans ?_
  refine (mul_le_mul_of_nonneg_right (mul_le_mul (k x hx') (k' z hz') n2 (n1.trans (k x hx'))) (mul_nonneg a1 a2)).trans_eq (by ring)

/-- Cauchy-Schwarz over the 14 leaves. -/
theorem cs14 (l : L16) {V : L16 → ℚ} {al al' : L16 → ℚ} (h : ∀ m ∈ M14 l, V m ≤ al (dx l m) * al' (dx l m)) {P P' : ℚ} (p0 : 0 ≤ P) (p0' : 0 ≤ P')
    (h1 : ∑ e ∈ E14, al e ^ 2 ≤ P ^ 2) (h2 : ∑ e ∈ E14, al' e ^ 2 ≤ P' ^ 2) : ∑ m ∈ M14 l, V m ≤ P * P' := by
  refine (sum_le_sum h).trans ?_
  rw [sum14 l fun e => al e * al' e]
  refine le_of_sq_le_sq ((sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_) (mul_nonneg p0 p0')
  rw [mul_pow]
  exact mul_le_mul h1 h2 (sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)

/-- Both coordinates closed: `j'` more hits in the middle one, `k'` in the last one. -/
theorem bh_add {q : ℕ} {kb kh : ℚ} {Y : Tab} (hb : YClo q kb Y) (hh : HClo q kh Y) {x j k : ℕ} (j' k' : ℕ) (hq : x + (j + j') + (k + k') ≤ q) :
    Y x (j + j') (k + k') ≤ kb ^ j' * kh ^ k' * Y x j k := by
  have b0 : 0 ≤ kb := zero_le_one.trans hb.k1
  have h0 : 0 ≤ kh := zero_le_one.trans hh.k1
  calc _ ≤ kh ^ k' * Y x (j + j') k := h_add hh k' (by omega)
    _ ≤ kh ^ k' * (kb ^ j' * Y x j k) := mul_le_mul_of_nonneg_left (clo_add hb j' (by omega)) (by positivity)
    _ = _ := by ring

/-! ### Relation H -/
/-- Common class outside both groups. -/
noncomputable def c1Hc (p : I → Own1 n) (t t' : Own1 n) : Finset I := c1L p t \ (c1G p t ∪ c1G p t')

structure Part4 (q : ℕ) (G G' H O : Finset I) : Prop where
  gg : Disjoint G G'
  go : Disjoint (G ∪ G') (H ∪ O)
  ho : Disjoint H O
  un : (G ∪ G') ∪ (H ∪ O) = univ
  card : G.card + G'.card + H.card + O.card = q
theorem Part4.all {q : ℕ} {G G' H O : Finset I} (h : Part4 q G G' H O) (P : Finset L16) (r : I → L16) :
    hs univ P r = hs G P r + hs G' P r + (hs H P r + hs O P r) := by
  rw [← h.un, hs_union h.go, hs_union h.gg, hs_union h.ho]

theorem partH {q : ℕ} (hI : Fintype.card I = q) (p : I → Own1 n) {t t' : Own1 n} (ht : t.2.val % 4 = t'.2.val % 4) (hg : ¬ (t.1.val % 2 = t'.1.val % 2 ∧ t.2 = t'.2)) :
    Part4 q (c1G p t) (c1G p t') (c1Hc p t t') (c1L p t)ᶜ ∧ c1L p t' = c1L p t ∧ c1L p t \ c1G p t = c1G p t' ∪ c1Hc p t t' ∧
      Disjoint (c1G p t') (c1Hc p t t') ∧ c1Hc p t' t = c1Hc p t t' := by
  have eL : c1L p t' = c1L p t := by ext i; rw [m1L, m1L, ht]
  have s1 := c1G_sub p t
  have s2 : c1G p t' ⊆ c1L p t := eL ▸ c1G_sub p t'
  have gg : Disjoint (c1G p t) (c1G p t') := by
    rw [disjoint_left]; intro i; rw [m1G, m1G]; rintro ⟨a1, a2⟩ ⟨b1, b2⟩; exact hg ⟨a1.symm.trans b1, a2.symm.trans b2⟩
  have go : Disjoint (c1G p t ∪ c1G p t') (c1Hc p t t' ∪ (c1L p t)ᶜ) := by
    rw [disjoint_left]; intro i; have := @s1 i; have := @s2 i; simp only [c1Hc, mem_union, mem_sdiff, mem_compl]; tauto
  have ho : Disjoint (c1Hc p t t') (c1L p t)ᶜ := disjoint_of_subset_left sdiff_subset disjoint_compl_right
  have un : (c1G p t ∪ c1G p t') ∪ (c1Hc p t t' ∪ (c1L p t)ᶜ) = univ := by
    ext i; simp only [c1Hc, mem_union, mem_sdiff, mem_compl, mem_univ, iff_true]; tauto
  refine ⟨⟨gg, go, ho, un, ?_⟩, eL, ?_, ?_, ?_⟩
  · rw [← hI, ← card_univ, ← un, card_union_of_disjoint go, card_union_of_disjoint gg, card_union_of_disjoint ho, ← add_assoc]
  · have gl := disjoint_left.mp gg; ext i; have := @s2 i; have := @gl i; simp only [c1Hc, mem_union, mem_sdiff]; tauto
  · rw [disjoint_left]; intro i; simp only [c1Hc, mem_union, mem_sdiff]; tauto
  · unfold c1Hc; rw [eL, union_comm]

/-- **Relation H.** Two targets with the same `x mod 4` and different groups. -/
theorem r1_H {q : ℕ} (hI : Fintype.card I = q) {E2 : ℕ → ℕ → ℚ} {e2 e1 kb kh : ℚ} {gs : List Fam} {Y P : Tab} {Φ : (I → Owner) → Owner → Owner → ℚ}
    (E20 : ∀ x y, x + y ≤ q → 0 ≤ E2 x y) (e20 : 0 ≤ e2) (e10 : 0 ≤ e1) (hgs : ∀ g ∈ gs, g.Ok q) (hb : YClo q kb Y) (hh : HClo q kh Y)
    (m2 : M2OK Φ fun a a' c H => E2 a a' * e2 ^ c * e1 ^ H) (m1 : M1OK q Φ (m1B gs)) (d : D0OK q Φ fun a b h a' b' h' _ => Y a b h * Y a' b' h')
    {K0 : Tb3} {KF : Fam → Tb3} {KH : L16 → Tb3} (hK0 : KWOK q e1 1 K0) (hKF : ∀ g ∈ gs, KWOK q g.be g.e0 (KF g)) (hKH : KPOK q kh kb KH) (hP : PrOK q (14 / 16) KH Y P)
    (p : I → Own1 n) (t t' : Own1 n) (ht : t.2.val % 4 = t'.2.val % 4) (hg : ¬ (t.1.val % 2 = t'.1.val % 2 ∧ t.2 = t'.2)) :
    pairRound1 Φ p t t' ≤ hV K0 E2 e2 e1 gs KF P (s1A p t) (s1B p t) (s1A p t') (s1B p t') ((c1L p t).card - (c1G p t).card - (c1G p t').card) (q - (c1L p t).card) := by
  have hne : t ≠ t' := fun e => hg (by rw [e]; exact ⟨rfl, rfl⟩)
  obtain ⟨Q, eL, eR, dR, eHc⟩ := partH hI p ht hg
  obtain ⟨_, _, eR', dR', _⟩ := partH hI p ht.symm fun e => hg ⟨e.1.symm, e.2.symm⟩
  rw [eHc] at eR' dR'
  have cO : (c1L p t)ᶜ.card = q - (c1L p t).card := by rw [card_compl, hI]
  have cL : (c1L p t).card ≤ q := hI ▸ card_le_univ _
  have g1 := card1G p t
  have g2 := card1G p t'
  have c := Q.card
  set G := c1G p t
  set G' := c1G p t'
  set H := c1Hc p t t'
  have cH : (c1L p t).card - G.card - G'.card = H.card := by omega
  rw [cH, ← cO]
  set O := (c1L p t)ᶜ with hO
  have cqG : G.card ≤ q := by omega
  have cqG' : G'.card ≤ q := by omega
  have q1 := pr1_nonneg p t
  have q2 := pr1_nonneg p t'
  have kb0 : 0 ≤ kb := zero_le_one.trans hb.k1
  have kh0 : 0 ≤ kh := zero_le_one.trans hh.k1
  -- next state of `t` and `t'`
  have S1 : ∀ l r, sB (fun i => nx1 (p i) (r i)) (nx1 t l) = hs G' {l} r + hs H {l} r := fun l r => by rw [(state1 p t l r).2.1, eR, hs_union dR]
  have S2 : ∀ l r, sB (fun i => nx1 (p i) (r i)) (nx1 t' l) = hs G {l} r + hs H {l} r := fun l r => by rw [(state1 p t' l r).2.1, eR', hs_union dR']
  have W : ∀ (P Q : Finset L16), Disjoint P Q → ∀ (S : Finset I) (x y z B : ℚ), ((P.card * x + Q.card * y + (16 - P.card - Q.card) * z) / 16) = B →
      umean (I → L16) (fun r => ∏ i ∈ S, w3 P Q x y z (r i)) = B ^ S.card := fun P Q h S x y z B hB => by
    simp_rw [w3_prod h]; rw [mean_w3 h, hB]
  rw [round_eq]
  refine (umean_mono fun l => ?_).trans_eq (umean_const L16 _)
  simp only [pr1_pair p hne]
  rw [← add_sum_erase _ _ (mem_univ l), sum15, ← add_assoc]
  unfold hV mg2
  rw [← g1, ← g2]
  refine add_le_add (add_le_add ?_ ?_) ?_
  · -- same leaf
    let wH : (I → L16) → ℚ := fun r => ∏ i ∈ H, w3 {l} {l + 8} e2 e1 1 (r i)
    let wO : (I → L16) → ℚ := fun r => ∏ i ∈ O, w3 {l, l + 8} ∅ e1 1 1 (r i)
    have wp : ∀ r, 0 ≤ wH r * wO r := fun r => by
      simp only [wH, wO, w3_prod (d8 l), w3_prod (disjoint_empty_right _)]; positivity
    have X := expG Q.gg Q.go l l (c := fun r => pr1 p t l r * (e1 ^ hs G {l + 8} r * 1 ^ (G.card - hs G {l} r - hs G {l + 8} r)))
      (c' := fun r => pr1 p t' l r * (e1 ^ hs G' {l + 8} r * 1 ^ (G'.card - hs G' {l} r - hs G' {l + 8} r))) (R := fun r => wH r * wO r)
      (fun r r' e => by simp only [pr1_dep p t l r r' e, hs_dep G _ r r' e]) (fun r r' e => by simp only [pr1_dep p t' l r r' e, hs_dep G' _ r r' e])
      (fun r => by have := q2 l r; positivity) (fun r => by have := q1 l r; positivity) ((w_dep _ H).mul (w_dep _ O)) wp E20 (by omega)
      (fun x hx => pr1_KW hK0 p t l cqG hx) (fun x hx => pr1_KW hK0 p t' l cqG' hx)
    rw [indep (w_dep _ H) (w_dep _ O) Q.ho, W _ _ (d8 l) H e2 e1 1 ((14 + e2 + e1) / 16) (by simp; ring),
      W _ _ (disjoint_empty_right _) O e1 1 1 ((14 + 2 * e1) / 16) (by rw [card2 (p8 l).symm]; simp; ring), ← mul_assoc] at X
    refine le_trans (umean_mono fun r => ?_) X
    have := m2 (fun i => nx1 (p i) (r i)) (nx1 t l) (nx1 t' l) ((nx_low t t' l l).mpr ⟨ht, rfl⟩) (fun e => hg ((nx_eq t t' l l).mp e).1)
    obtain ⟨a1, _, a3, _⟩ := state1 p t l r
    obtain ⟨b1, _, _, _⟩ := state1 p t' l r
    have u2 := Q.all {l + 8} r
    rw [card_G, S1, a1, b1, a3, show hs G {l} r + (hs G' {l} r + hs H {l} r) - hs G {l} r - hs G' {l} r = hs H {l} r by omega] at this
    refine (mul_le_mul_of_nonneg_left this (mul_nonneg (q1 l r) (q2 l r))).trans_eq ?_
    simp only [wH, wO, w3_prod (d8 l), w3_prod (disjoint_empty_right _), one_pow, mul_one, hs_pair]
    rw [u2, show hs (c1L p t)ᶜ {l} r + (hs G {l + 8} r + hs G' {l + 8} r + (hs H {l + 8} r + hs O {l + 8} r)) =
      hs G {l + 8} r + hs G' {l + 8} r + hs H {l + 8} r + (hs O {l} r + hs O {l + 8} r) by rw [← hO]; omega, pow_add, pow_add, pow_add]
    ring
  · -- the leaf `l + 8`
    refine le_trans (umean_mono fun r => ?_) (mean_list gs (F := fun g r => pr1 p t l r * pr1 p t' (l + 8) r *
      (g.E (hs G {l} r) (hs G' {l + 8} r) * g.be ^ (hs G' {l} r + hs H {l} r + (hs G {l + 8} r + hs H {l + 8} r)) * g.e1 ^ (hs O {l} r + hs O {l + 8} r) *
        g.e0 ^ (q - (hs univ {l} r + hs univ {l + 8} r)))) fun g hgm => ?_)
    · have := m1 (fun i => nx1 (p i) (r i)) (nx1 t l) (nx1 t' (l + 8)) ((nx_last t t' l (l + 8)).mpr (by rw [p88]; simp))
        (fun e => p8 l ((nx_low t t' l (l + 8)).mp e).2.symm)
      obtain ⟨a1, _, _, a4⟩ := state1 p t l r
      obtain ⟨b1, _, _, _⟩ := state1 p t' (l + 8) r
      have u1 := Q.all {l} r
      have u2 := Q.all {l + 8} r
      rw [card_G, card_G, S1, S2, a1, b1, a4, show hs univ {l} r + hs univ {l + 8} r - (hs G {l} r + (hs G' {l} r + hs H {l} r)) -
        (hs G' {l + 8} r + (hs G {l + 8} r + hs H {l + 8} r)) = hs O {l} r + hs O {l + 8} r by omega] at this
      refine (mul_le_mul_of_nonneg_left this (mul_nonneg (q1 l r) (q2 (l + 8) r))).trans_eq ?_
      unfold m1B; rw [← List.sum_map_mul_left]
    · have ok := hgs g hgm
      have be0 := ok.be0
      have e10 := ok.e10
      have e00 := ok.e00
      let wH : (I → L16) → ℚ := fun r => ∏ i ∈ H, w3 {l, l + 8} ∅ g.be 1 g.e0 (r i)
      let wO : (I → L16) → ℚ := fun r => ∏ i ∈ O, w3 {l, l + 8} ∅ g.e1 1 g.e0 (r i)
      have wp : ∀ r, 0 ≤ wH r * wO r := fun r => by
        simp only [wH, wO, w3_prod (disjoint_empty_right _)]; positivity
      have X := expG Q.gg Q.go l (l + 8) (c := fun r => pr1 p t l r * (g.be ^ hs G {l + 8} r * g.e0 ^ (G.card - hs G {l} r - hs G {l + 8} r)))
        (c' := fun r => pr1 p t' (l + 8) r * (g.be ^ hs G' {l + 8 + 8} r * g.e0 ^ (G'.card - hs G' {l + 8} r - hs G' {l + 8 + 8} r))) (R := fun r => wH r * wO r)
        (fun r r' e => by simp only [pr1_dep p t l r r' e, hs_dep G _ r r' e]) (fun r r' e => by simp only [pr1_dep p t' (l + 8) r r' e, hs_dep G' _ r r' e])
        (fun r => by have := q2 (l + 8) r; positivity) (fun r => by have := q1 l r; positivity) ((w_dep _ H).mul (w_dep _ O)) wp ok.E0 (by omega)
        (fun x hx => pr1_KW (hKF g hgm) p t l cqG hx) (fun x hx => pr1_KW (hKF g hgm) p t' (l + 8) cqG' hx)
      rw [indep (w_dep _ H) (w_dep _ O) Q.ho, W _ _ (disjoint_empty_right _) H g.be 1 g.e0 ((14 * g.e0 + 2 * g.be) / 16) (by rw [card2 (p8 l).symm]; simp; ring),
        W _ _ (disjoint_empty_right _) O g.e1 1 g.e0 ((14 * g.e0 + 2 * g.e1) / 16) (by rw [card2 (p8 l).symm]; simp; ring), ← mul_assoc] at X
      refine le_trans (le_of_eq (umean_congr fun r => ?_)) X
      simp only [wH, wO, w3_prod (disjoint_empty_right _), hs_empty, pow_zero, mul_one, Nat.sub_zero, hs_pair, p88]
      have u1 := Q.all {l} r
      have u2 := Q.all {l + 8} r
      have b1 := hs_le G {l, l + 8} r
      have b2 := hs_le G' {l, l + 8} r
      have b3 := hs_le H {l, l + 8} r
      have b4 := hs_le O {l, l + 8} r
      rw [hs_pair] at b1 b2 b3 b4
      rw [show q - (hs univ {l} r + hs univ {l + 8} r) = (G.card - hs G {l} r - hs G {l + 8} r) + (G'.card - hs G' {l + 8} r - hs G' {l} r) +
        (H.card - (hs H {l} r + hs H {l + 8} r)) + (O.card - (hs O {l} r + hs O {l + 8} r)) by omega]
      simp only [pow_add]
      ring
  · -- 14 leaves
    obtain ⟨p0, p1⟩ := hP (s1A p t) (s1B p t) H.card (by omega)
    obtain ⟨p0', p1'⟩ := hP (s1A p t') (s1B p t') H.card (by omega)
    refine cs14 l (fun m hm => ?_) p0 p0' p1 p1'
    obtain ⟨h1, h2⟩ := mem14 hm
    rw [← g1, ← g2]
    have X := prodG Q.gg Q.go l m (c := fun r => pr1 p t l r * (kh ^ (hs G {l + 8} r + hs G {m + 8} r) * kb ^ hs G {m} r))
      (c' := fun r => pr1 p t' m r * (kh ^ (hs G' {m + 8} r + hs G' {l + 8} r) * kb ^ hs G' {l} r))
      (R := fun x z r => Zt Y H O l x r * Zt Y H O m z r)
      (fun r r' e => by simp only [pr1_dep p t l r r' e, hs_dep G _ r r' e]) (fun r r' e => by simp only [pr1_dep p t' m r r' e, hs_dep G' _ r r' e])
      (fun r => by have := q1 l r; positivity) (fun r => by have := q2 m r; positivity)
      (fun x z => by have := (Zt_dep Y H O l x).mul (Zt_dep Y H O m z); rwa [union_self] at this)
      (A := fun x => b16 (14 / 16) Y x H.card (q - s1A p t - s1B p t - H.card)) (A' := fun x => b16 (14 / 16) Y x H.card (q - s1A p t' - s1B p t' - H.card))
      (fun x hx => b16_nn (by norm_num) hb.nn (by omega)) (fun x hx => b16_nn (by norm_num) hb.nn (by omega))
      (fun x hx z hz => by
        refine (Zt_neg hb.toYOk h1 h2 (by omega) (by omega)).trans ?_
        rw [mean_Z0 Y Q.ho, mean_Z0 Y Q.ho]
        exact mul_le_mul (b16_mono (by norm_num) hb.toYOk (by omega) (by omega)) (b16_mono (by norm_num) hb.toYOk (by omega) (by omega))
          (b16_nn (by norm_num) hb.nn (by omega)) (b16_nn (by norm_num) hb.nn (by omega)))
      (fun x hx => pr1_KP hKH p t hm cqG hx) (fun x hx => pr1_KP hKH p t' ((sym14 l m).mp hm) cqG' hx)
    rw [dx_comm m l] at X
    refine le_trans (umean_mono fun r => ?_) X
    have := d (fun i => nx1 (p i) (r i)) (nx1 t l) (nx1 t' m) (fun e => by
      have := (nx_last t' t m l).mp e.symm
      simp only [mem_insert, mem_singleton] at this; tauto)
    obtain ⟨a1, _, a3, _⟩ := state1 p t l r
    obtain ⟨b1, _, b3, _⟩ := state1 p t' m r
    rw [eL] at b3
    simp only [a1, b1, a3, b3, S1, S2] at this
    -- one side
    have side : ∀ (G G' : Finset I), G.card + G'.card + H.card + O.card = q → (∀ P : Finset L16, hs univ P r = hs G P r + hs G' P r + (hs H P r + hs O P r)) → ∀ l : L16,
        0 ≤ Y (hs G {l} r) (hs G' {l} r + hs H {l} r) (hs O {l} r + hs univ {l + 8} r) ∧
        Y (hs G {l} r) (hs G' {l} r + hs H {l} r) (hs O {l} r + hs univ {l + 8} r) ≤
          kb ^ hs G' {l} r * kh ^ (hs G {l + 8} r + hs G' {l + 8} r) * Zt Y H O l (hs G {l} r) r := fun G G' c al l => by
      have b1 := hs_le G {l, l + 8} r
      have b2 := hs_le G' {l, l + 8} r
      have b3 := hs_le H {l, l + 8} r
      have b4 := hs_le O {l, l + 8} r
      rw [hs_pair] at b1 b2 b3 b4
      have u2 := al {l + 8}
      refine ⟨hb.nn _ _ _ (by omega), ?_⟩
      have := bh_add hb hh (x := hs G {l} r) (j := hs H {l} r) (k := hs H {l + 8} r + hs O {l, l + 8} r) (hs G' {l} r) (hs G {l + 8} r + hs G' {l + 8} r) (by rw [hs_pair]; omega)
      refine le_trans (le_of_eq ?_) this
      rw [hs_pair, u2]; congr 1 <;> omega
    obtain ⟨n1, v1⟩ := side G G' c (fun P => Q.all P r) l
    obtain ⟨n2, v2⟩ := side G' G (by omega) (fun P => by rw [Q.all P r, add_comm (hs G P r)]) m
    have := this.trans (mul_le_mul v1 v2 n2 (n1.trans v1))
    refine (mul_le_mul_of_nonneg_left this (mul_nonneg (q1 l r) (q2 m r))).trans_eq ?_
    simp only [pow_add]; ring
end P512S
