import ShrincsGolfCandidate.S2795.PairR1Core
/-! Round 1, two targets of one group: the three kinds of next leaf. -/
namespace P512S
set_option linter.unusedSectionVars false
open ShrincsGolfCandidate.M167_2832.OccFirewall (umean umean_const umean_mono umean_nonneg umean_congr umean_mul_left
  umean_mul_right umean_sum umean_prod umean_equiv umean_add)
open ShrincsGolfCandidate.M167_2832.OccDPBridge (umean_comm)
open Finset Function
variable {I : Type} [Fintype I] [DecidableEq I] {n : ℕ}

/-- The group `G`, two more classes `H`, `O`, and `q` signatures in all. -/
structure Part (q : ℕ) (G H O : Finset I) : Prop where
  GH : Disjoint G H
  GO : Disjoint G O
  HO : Disjoint H O
  un : G ∪ H ∪ O = univ
  card : G.card + H.card + O.card = q

theorem Part.all {q : ℕ} {G H O : Finset I} (h : Part q G H O) (P : Finset L16) (r : I → L16) : hs univ P r = hs G P r + hs H P r + hs O P r := by
  rw [← h.un, hs_union (disjoint_union_left.mpr ⟨h.GO, h.HO⟩), hs_union h.GH]
theorem Part.dis {q : ℕ} {G H O : Finset I} (h : Part q G H O) : Disjoint G (H ∪ O) := disjoint_union_right.mpr ⟨h.GH, h.GO⟩

theorem part1 {q : ℕ} (hI : Fintype.card I = q) (p : I → Own1 n) (t : Own1 n) : Part q (c1G p t) (c1L p t \ c1G p t) (c1L p t)ᶜ where
  GH := disjoint_sdiff
  GO := disjoint_of_subset_left (c1G_sub p t) disjoint_compl_right
  HO := disjoint_of_subset_left sdiff_subset disjoint_compl_right
  un := by rw [union_sdiff_of_subset (c1G_sub p t), union_compl]
  card := by
    have := card_le_univ (c1L p t)
    have := card_le_card (c1G_sub p t)
    rw [card_sdiff_of_subset (c1G_sub p t), card_compl, ← hI]; omega

/-- A table value, with the cost of the own hits at `l + 8`. -/
theorem side1 {q : ℕ} {G H O : Finset I} (h : Part q G H O) {κ : ℚ} {U : Tab} (T : HClo q κ U) (l : L16) (r : I → L16) :
    0 ≤ U (hs G {l} r) (hs H {l} r) (hs O {l} r + hs univ {l + 8} r) ∧
    U (hs G {l} r) (hs H {l} r) (hs O {l} r + hs univ {l + 8} r) ≤ κ ^ hs G {l + 8} r * Zt U H O l (hs G {l} r) r := by
  have a1 := h.all {l + 8} r
  have b1 := hs_le G {l, l + 8} r
  have b2 := hs_le H {l, l + 8} r
  have b3 := hs_le O {l, l + 8} r
  have c := h.card
  rw [hs_pair] at b1 b2 b3
  refine ⟨T.nn _ _ _ (by omega), ?_⟩
  have := h_add T (a := hs G {l} r) (b := hs H {l} r) (h := hs H {l + 8} r + hs O {l, l + 8} r) (hs G {l + 8} r) (by rw [hs_pair]; omega)
  rw [hs_pair] at this
  rw [a1, show hs O {l} r + (hs G {l + 8} r + hs H {l + 8} r + hs O {l + 8} r) =
    hs H {l + 8} r + (hs O {l} r + hs O {l + 8} r) + hs G {l + 8} r by omega]
  refine this.trans_eq ?_
  unfold Zt; rw [hs_pair]

/-- **Same next leaf.** -/
theorem diagZ {q : ℕ} {G H O : Finset I} (h : Part q G H O) {κ : ℚ} {U : Tab} (T : HClo q κ U) (l : L16) {f : (I → L16) → ℚ} (f0 : ∀ r, 0 ≤ f r) (fD : Dep G f) :
    umean (I → L16) (fun r => f r * U (hs G {l} r) (hs H {l} r) (hs O {l} r + hs univ {l + 8} r)) ≤
      ∑ x ∈ range (G.card + 1), umean (I → L16) (fun r => if hs G {l} r = x then f r * κ ^ hs G {l + 8} r else 0) * b16 (14 / 16) U x H.card O.card := by
  have s := split1 h.dis l (c := fun r => f r * κ ^ hs G {l + 8} r) (fun r r' e => by simp only [fD r r' e, hs_dep G _ r r' e]) (R := Zt U H O l) (Zt_dep U H O l)
  simp only [mean_Z0 U h.HO] at s
  rw [← s]
  exact umean_mono fun r => by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (side1 h T l r).2 (f0 r)

/-- **Next leaf in another pair, one product of tables.** -/
theorem wPart {q : ℕ} {G H O : Finset I} (h : Part q G H O) {κ : ℚ} {U : Tab} (T : HClo q κ U) (hU : YOk q U) {l m : L16} (h1 : m ≠ l) (h2 : m ≠ l + 8)
    {f : (I → L16) → ℚ} (f0 : ∀ r, 0 ≤ f r) (fD : Dep G f) :
    umean (I → L16) (fun r => f r * (U (hs G {l} r) (hs H {l} r) (hs O {l} r + hs univ {l + 8} r) * U (hs G {m} r) (hs H {m} r) (hs O {m} r + hs univ {m + 8} r))) ≤
      ∑ x ∈ range (G.card + 1), ∑ z ∈ range (G.card - x + 1),
        umean (I → L16) (fun r => if hs G {l} r = x ∧ hs G {m} r = z then f r * κ ^ (hs G {l + 8} r + hs G {m + 8} r) else 0) *
          (b16 (14 / 16) U x H.card O.card * b16 (14 / 16) U z H.card O.card) := by
  have k0 : 0 ≤ κ := zero_le_one.trans T.k1
  have s := split2 h.dis h1.symm (c := fun r => f r * κ ^ (hs G {l + 8} r + hs G {m + 8} r)) (fun r r' e => by simp only [fD r r' e, hs_dep G _ r r' e])
    (R := fun x z r => Zt U H O l x r * Zt U H O m z r) (fun x z => by
      have := (Zt_dep U H O l x).mul (Zt_dep U H O m z); rwa [union_self] at this)
  refine le_trans (umean_mono fun r => ?_) (s.le.trans (sum_le_sum fun x hx => sum_le_sum fun z hz => ?_))
  · obtain ⟨p1, u1⟩ := side1 h T l r
    obtain ⟨p2, u2⟩ := side1 h T m r
    refine (mul_le_mul_of_nonneg_left (mul_le_mul u1 u2 p2 (p1.trans u1)) (f0 r)).trans_eq ?_
    rw [pow_add]; ring
  · have hx' := mem_range.mp hx
    have hz' := mem_range.mp hz
    have c := h.card
    refine mul_le_mul_of_nonneg_left ?_ (umean_nonneg fun r => ?_)
    · rw [← mean_Z0 U h.HO l x, ← mean_Z0 U h.HO m z]
      exact Zt_neg hU h1 h2 (by omega) (by omega)
    · have := f0 r; split_ifs <;> positivity

theorem dq {l m : L16} (h1 : m ≠ l) (h2 : m ≠ l + 8) : Disjoint ({l, m} : Finset L16) {l + 8, m + 8} ∧ Disjoint ({l, l + 8} : Finset L16) {m, m + 8} ∧
    Disjoint ({l + 8} : Finset L16) {m + 8} := by revert h1 h2; revert l m; decide

/-- **Next leaf in another pair, one merge term.** -/
theorem tPart {q : ℕ} {G H O : Finset I} (h : Part q G H O) {κ : ℚ} {T : Tb4} (T0 : ∀ a b c d, a + b + c + d ≤ q → 0 ≤ T a b c d) {v u u' : ℚ}
    (v0 : 0 ≤ v) (u0 : 0 ≤ u) (uu : u ≤ u') (vu : v ≤ κ * u') {l m : L16} (h1 : m ≠ l) (h2 : m ≠ l + 8) {f : (I → L16) → ℚ} (f0 : ∀ r, 0 ≤ f r) (fD : Dep G f) :
    umean (I → L16) (fun r => f r * (T (hs G {l} r) (hs H {l} r) (hs G {m} r) (hs H {m} r) *
        v ^ (hs O {l} r + hs univ {l + 8} r + (hs O {m} r + hs univ {m + 8} r)) * u ^ (q - (hs univ {l} r + hs univ {l + 8} r) - (hs univ {m} r + hs univ {m + 8} r)))) ≤
      ∑ x ∈ range (G.card + 1), ∑ z ∈ range (G.card - x + 1),
        umean (I → L16) (fun r => if hs G {l} r = x ∧ hs G {m} r = z then f r * κ ^ (hs G {l + 8} r + hs G {m + 8} r) else 0) *
          (u' ^ (G.card - x - z) * tri H.card (1 / 16) (1 / 16) ((12 * u' + 2 * v) / 16) (fun j k => T x j z k) * ((12 * u' + 4 * v) / 16) ^ O.card) := by
  obtain ⟨d1, d2, d3⟩ := dq h1 h2
  have u0' := u0.trans uu
  let wH : (I → L16) → ℚ := fun r => ∏ i ∈ H, w3 {l, m} {l + 8, m + 8} 1 v u' (r i)
  let wO : (I → L16) → ℚ := fun r => ∏ i ∈ O, w3 ({l, l + 8} ∪ {m, m + 8}) ∅ v 1 u' (r i)
  let RH : ℕ → ℕ → (I → L16) → ℚ := fun x z r => wH r * T x (hs H {l} r) z (hs H {m} r)
  have RD : ∀ x z, Dep H (RH x z) := fun x z r r' e => by simp only [RH, wH, w_dep _ H r r' e, hs_dep H _ r r' e]
  have OD : Dep O wO := w_dep _ O
  have s := split2 h.dis h1.symm (c := fun r => f r * κ ^ (hs G {l + 8} r + hs G {m + 8} r)) (fun r r' e => by simp only [fD r r' e, hs_dep G _ r r' e])
    (R := fun x z r => u' ^ (G.card - x - z) * (RH x z r * wO r)) (fun x z => ((RD x z).mul OD).comp fun a => u' ^ (G.card - x - z) * a)
  have M : ∀ x z, umean (I → L16) (fun r => u' ^ (G.card - x - z) * (RH x z r * wO r)) =
      u' ^ (G.card - x - z) * tri H.card (1 / 16) (1 / 16) ((12 * u' + 2 * v) / 16) (fun j k => T x j z k) * ((12 * u' + 4 * v) / 16) ^ O.card := fun x z => by
    rw [umean_mul_left, indep (RD x z) OD h.HO, mul_assoc]
    congr 2
    · simp only [RH, wH]
      rw [mean_tri1 h1.symm _ (by simp [w3]) (by simp [w3]) H fun j k => T x j z k, sum_w3 d1, card2 h1.symm, card2 (by simpa using h1.symm)]
      congr 1; push_cast; ring
    · simp only [wO]
      rw [mean_w]; unfold umean
      rw [sum_w3 (disjoint_empty_right _), card_union_of_disjoint d2, card2 (p8 l).symm, card2 (p8 m).symm]
      congr 1; simp; ring
  simp only [M] at s
  rw [← s]
  refine umean_mono fun r => ?_
  rw [mul_assoc (f r)]
  refine mul_le_mul_of_nonneg_left ?_ (f0 r)
  simp only [RH, wH, wO, w3_prod d1, w3_prod (disjoint_empty_right _), hs_empty, pow_zero, mul_one, one_pow, one_mul, Nat.sub_zero]
  have a1 := h.all {l} r
  have a2 := h.all {l + 8} r
  have a3 := h.all {m} r
  have a4 := h.all {m + 8} r
  have dlm : Disjoint ({l} : Finset L16) {m} := by simpa using h1.symm
  have H1 : hs H {l, m} r = hs H {l} r + hs H {m} r := by rw [insert_eq, hs_leaf dlm]
  have H2 : hs H {l + 8, m + 8} r = hs H {l + 8} r + hs H {m + 8} r := by rw [insert_eq, hs_leaf d3]
  have four : ∀ S : Finset I, hs S ({l, l + 8} ∪ {m, m + 8}) r = hs S {l} r + hs S {l + 8} r + (hs S {m} r + hs S {m + 8} r) := fun S => by
    rw [hs_leaf d2, hs_pair, hs_pair]
  have b1 := hs_le G ({l, l + 8} ∪ {m, m + 8}) r
  have b2 := hs_le H ({l, l + 8} ∪ {m, m + 8}) r
  have b3 := hs_le O ({l, l + 8} ∪ {m, m + 8}) r
  rw [four] at b1 b2 b3
  have c := h.card
  rw [H1, H2, four O]
  have t0 := T0 (hs G {l} r) (hs H {l} r) (hs G {m} r) (hs H {m} r) (by omega)
  set x := hs G {l} r
  set z := hs G {m} r
  set j := hs H {l} r
  set k := hs H {m} r
  set g := hs G {l + 8} r + hs G {m + 8} r with hg
  set e := hs H {l + 8} r + hs H {m + 8} r with he
  set o := hs O {l} r + hs O {l + 8} r + (hs O {m} r + hs O {m + 8} r) with ho
  rw [show hs O {l} r + hs univ {l + 8} r + (hs O {m} r + hs univ {m + 8} r) = g + e + o by omega,
    show q - (hs univ {l} r + hs univ {l + 8} r) - (hs univ {m} r + hs univ {m + 8} r) = (G.card - x - z - g) + (H.card - (j + k) - e) + (O.card - o) by omega]
  have U1 : u ^ (G.card - x - z - g + (H.card - (j + k) - e) + (O.card - o)) ≤ u' ^ (G.card - x - z - g + (H.card - (j + k) - e) + (O.card - o)) :=
    pow_le_pow_left₀ u0 uu _
  have V1 : v ^ g ≤ (κ * u') ^ g := pow_le_pow_left₀ v0 vu _
  have ku : 0 ≤ κ * u' := v0.trans vu
  calc _ ≤ T x j z k * v ^ (g + e + o) * u' ^ (G.card - x - z - g + (H.card - (j + k) - e) + (O.card - o)) := mul_le_mul_of_nonneg_left U1 (by positivity)
    _ = T x j z k * v ^ e * v ^ o * u' ^ (G.card - x - z - g) * u' ^ (H.card - (j + k) - e) * u' ^ (O.card - o) * v ^ g := by rw [pow_add, pow_add, pow_add, pow_add]; ring
    _ ≤ T x j z k * v ^ e * v ^ o * u' ^ (G.card - x - z - g) * u' ^ (H.card - (j + k) - e) * u' ^ (O.card - o) * (κ * u') ^ g := mul_le_mul_of_nonneg_left V1 (by positivity)
    _ = _ := by
      rw [mul_pow, show G.card - x - z = G.card - x - z - g + g by omega, pow_add u' (G.card - x - z - g) g, Nat.add_sub_cancel]; ring

/-- **Next leaf `l + 8`.** -/
theorem ePart {q : ℕ} {G H O : Finset I} (h : Part q G H O) (g : Fam) (l : L16) {f : (I → L16) → ℚ} (fD : Dep G f) :
    umean (I → L16) (fun r => f r * (g.E (hs G {l} r) (hs G {l + 8} r) * g.be ^ (hs H {l} r + hs H {l + 8} r) * g.e1 ^ (hs O {l} r + hs O {l + 8} r) *
        g.e0 ^ (q - (hs univ {l} r + hs univ {l + 8} r)))) =
      ∑ x ∈ range (G.card + 1), ∑ z ∈ range (G.card - x + 1),
        umean (I → L16) (fun r => if hs G {l} r = x ∧ hs G {l + 8} r = z then f r * g.e0 ^ (G.card - x - z) else 0) * m81 g x z H.card O.card := by
  let wH : (I → L16) → ℚ := fun r => ∏ i ∈ H, w3 {l, l + 8} ∅ g.be 1 g.e0 (r i)
  let wO : (I → L16) → ℚ := fun r => ∏ i ∈ O, w3 {l, l + 8} ∅ g.e1 1 g.e0 (r i)
  have s := split2 h.dis (p8 l).symm fD (R := fun x z r => g.e0 ^ (G.card - x - z) * g.E x z * (wH r * wO r))
    (fun x z => ((w_dep _ H).mul (w_dep _ O)).comp fun a => g.e0 ^ (G.card - x - z) * g.E x z * a)
  have W : ∀ (y : ℚ) (S : Finset I), umean (I → L16) (fun r => ∏ i ∈ S, w3 {l, l + 8} ∅ y 1 g.e0 (r i)) = ((14 * g.e0 + 2 * y) / 16) ^ S.card := fun y S => by
    rw [mean_w]; unfold umean; rw [sum_w3 (disjoint_empty_right _), card2 (p8 l).symm]; congr 1; simp; ring
  have M : ∀ x z, umean (I → L16) (fun r => g.e0 ^ (G.card - x - z) * g.E x z * (wH r * wO r)) = g.e0 ^ (G.card - x - z) * m81 g x z H.card O.card := fun x z => by
    rw [umean_mul_left, indep (w_dep _ H) (w_dep _ O) h.HO, W, W]; unfold m81; ring
  simp only [M] at s
  refine (umean_congr fun r => ?_).trans (s.trans (sum_congr rfl fun x _ => sum_congr rfl fun z _ => ?_))
  · simp only [wH, wO, w3_prod (disjoint_empty_right _), hs_empty, pow_zero, mul_one, Nat.sub_zero, hs_pair]
    have a1 := h.all {l} r
    have a2 := h.all {l + 8} r
    have b1 := hs_le G {l, l + 8} r
    have b2 := hs_le H {l, l + 8} r
    have b3 := hs_le O {l, l + 8} r
    have c := h.card
    rw [hs_pair] at b1 b2 b3
    rw [show q - (hs univ {l} r + hs univ {l + 8} r) = (G.card - hs G {l} r - hs G {l + 8} r) + (H.card - (hs H {l} r + hs H {l + 8} r)) +
      (O.card - (hs O {l} r + hs O {l + 8} r)) by omega, pow_add, pow_add]
    ring
  · rw [← mul_assoc, ← umean_mul_right]
    congr 1
    exact umean_congr fun r => by split_ifs <;> simp
end P512S
