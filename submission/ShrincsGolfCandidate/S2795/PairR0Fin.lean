import ShrincsGolfCandidate.S2795.PairR0Main
/-! Round 0: one group, the relations M and P2, the whole round. -/
namespace P512S
set_option linter.unusedSectionVars false
open ShrincsGolfCandidate.M167_2832.OccFirewall (umean umean_const umean_mono umean_nonneg umean_congr umean_mul_left
  umean_mul_right umean_sum umean_prod umean_equiv umean_add)
open Finset Function
variable {I : Type} [Fintype I] [DecidableEq I] {n g go : ℕ}

/-- Hits of two leaves of one group. -/
def Kx (N : ℕ) : Finset (ℕ × ℕ) := (range (N + 1) ×ˢ range (N + 1)).filter fun k => k.1 + k.2 ≤ N
theorem sumK (N : ℕ) (f : ℕ → ℕ → ℚ) : ∑ k ∈ Kx N, f k.1 k.2 = ∑ x ∈ range (N + 1), ∑ z ∈ range (N - x + 1), f x z := by
  unfold Kx
  rw [sum_filter, sum_product]
  refine sum_congr rfl fun x hx => ?_
  rw [← sum_filter]
  refine sum_congr ?_ fun _ _ => rfl
  ext z; have := mem_range.mp hx; simp only [mem_filter, mem_range]; omega

theorem Ec_self (u : Fin n) : (Wc u)ᶜ = Ec u u := by unfold Ec; rw [union_self]
theorem two_le (S : Finset I) {l m : L16} (h : l ≠ m) (r : S → L16) : hs univ {l} r + hs univ {m} r ≤ S.card := by
  rw [← hs_leaf (by simpa using h)]
  refine (hs_le _ _ _).trans_eq ?_
  rw [card_univ, Fintype.card_coe]

/-- **One first group, two leaves** (same owner or not). -/
theorem selfG [NeZero (go * 2)] (h2 : 2 ≤ go) {q : ℕ} (hI : Fintype.card I = q) {X : R1T} (hX : X.Ok q) {Φ : (I → Own1 (go * 2)) → Own1 (go * 2) → Own1 (go * 2) → ℚ}
    {Ψ : (I → Own1 (go * 2)) → Own1 (go * 2) → ℚ} (hV : Val1 q X Φ Ψ) {L : R0T} (hL : L.Ok q X) (u : Fin (go * 2)) {l m : L16} (hlm : l ≠ m) (a b : Fin g) :
    umean (I → Own1 (go * 2)) (fun P => cv2 P (u, a) (u, b) l m * Φ P (u, l) (u, m)) ≤ selfE q go X L (dx l m) := by
  set e := dx l m with he
  have e0 : e ≠ 0 := fun h => hlm ((dx0 l m).mp h).symm
  have em : dx l e = m := dx_inv l m
  set cl := clF (u, l) (u, m) with hcl
  have h0 : ∀ x, cl (u, x) = 0 ↔ x ∈ ({l} : Finset L16) := fun x => by
    simp only [hcl, clF, ca, mem_singleton, Prod.mk.injEq, true_and]; split_ifs <;> simp_all
  have h1 : ∀ x, cl (u, x) = 1 ↔ x ∈ ({m} : Finset L16) := fun x => by
    simp only [hcl, clF, ca, mem_singleton, Prod.mk.injEq, true_and]; split_ifs <;> simp_all
  have hE : ∀ c ∈ Ec u u, cl c ≠ 0 ∧ cl c ≠ 1 := fun c hc => by
    simp only [Ec, Wc, mem_compl, mem_union, mem_filter, mem_univ, true_and, not_or] at hc
    simp only [hcl, clF, ca]
    rw [if_neg fun h => hc.1 (by rw [h]), if_neg fun h => hc.2 (by rw [h])]
    split_ifs <;> simp
  have hw : ∀ (f : Fm0) x, wF f (cl (u, x)) = wt e 1 f.t f.v (dx l x) := fun f x => by
    rw [he, wt_dx]; simp only [hcl, clF, ca, Prod.mk.injEq, true_and, decide_true]
    split_ifs <;> simp_all [wF]
  have hp : ∀ x, wP X.kb X.kh (cl (u, x)) = wt e 1 (X.kk e) 1 (dx l x) := fun x => by
    rw [he, wt_dx]; simp only [hcl, clF, ca, R1T.kk, dx4, Prod.mk.injEq, true_and, decide_true, eq_comm (a := m.val % 4)]
    split_ifs <;> simp_all [wP]
  obtain ⟨c2, c3, c4, c5, c6, c7, o0⟩ := celS_ok h2 u hlm
  have key := cond1 u (fun P => cv2 P (u, a) (u, b) l m * Φ P (u, l) (u, m))
    (fun N => ((X.fs e).map fun f => tB q (go * 2) (L.FS f e) (fF go (celS go) e f) N).sum + tB q (go * 2) (L.PS e) (pF go (celS go) e (X.P e)) N) fun S => ?_
  · rw [hI, bin1_add, bin1_list] at key
    exact key
  have cq : S.card ≤ q := hI ▸ card_le_univ _
  have cZ := Fintype.card_coe S
  let c : (I → Own1 (go * 2)) → ℚ := fun P => inC (Wc u) S P * pz02 univ l m (lf S P)
  have c0 : ∀ P, 0 ≤ c P := fun P => mul_nonneg (inC_nn _ _ _) (pz02_nonneg _ _ _ _)
  have law : ∀ (w8 : Fin 8 → ℚ) (w : L16 → ℚ) (T : Tb3), (∀ x, w8 (cl (u, x)) = w (dx l x)) → TLOK q e w T → ∀ k ∈ Kx S.card,
      umean (I → Own1 (go * 2)) (fun P => if (nc cl S P 0, nc cl S P 1) = k then c P * ∏ i ∈ S, w8 (cl (P i)) else 0) ≤ (1 / (go * 2 : ℕ)) ^ S.card * T S.card k.1 k.2 :=
    fun w8 w T hw hT k hk => by
      simp only [Kx, mem_filter] at hk
      have := hT S l k.1 k.2 (by omega) (by omega)
      rw [em, cZ] at this
      refine (own1J h0 h1 hw S (pz02 univ l m) k).trans_le (mul_le_mul_of_nonneg_left (le_trans (le_of_eq (umean_congr fun r => ?_)) this) (by positivity))
      simp only [Prod.ext_iff]
  have M := farX hI (cl := cl) (E := Ec u u) hE c2 c3 c4 c5 c6 c7 o0 (U := S) (c := c) (X := fun P => vF (X.fs e) (X.P e) (nc cl univ P)) c0
    (fun P P' h => by simp only [c, inC_dep _ S P P' h, lf_dep S P P' h]) (K := Kx S.card)
    (fun P hP => by
      have p1 := inC_ne (left_ne_zero_of_mul hP)
      rw [nc_lf h0 p1, nc_lf h1 p1]
      have := two_le S hlm (lf S P)
      simp only [Kx, mem_filter, mem_product, mem_range]; omega)
    (fun k hk => (mem_filter.mp hk).2) (hX.f e) (hX.b e) (hX.h e) (fun P _ => le_rfl)
    (J := fun f k => (1 / (go * 2 : ℕ)) ^ S.card * L.FS f e S.card k.1 k.2) (JP := fun k => (1 / (go * 2 : ℕ)) ^ S.card * L.PS e S.card k.1 k.2)
    (fun f hf k hk => law _ _ _ (hw f) (hL.fs e e0 f hf) k hk) (fun k hk => law _ _ _ hp (hL.ps e e0) k hk)
  refine le_trans (umean_mono fun P => ?_) (M.trans_eq ?_)
  · simp only [c]
    rw [Ec_self, mul_assoc, mul_assoc]
    refine inC_le fun p1 => ?_
    rw [mul_left_comm (pz02 univ l m (lf S P))]
    refine inC_le fun p2 => ?_
    rw [cv2_one p1 (out1 (by rw [Ec_self]; exact p2)) a b l m]
    have s := nc_sum cl univ P
    rw [card_univ, hI] at s
    have v := val_F hI hV (t := (u, l)) (t' := (u, m)) (fun h => hlm h.2) P
    exact (mul_le_mul_of_nonneg_left v (q2_nonneg _ _ _ _ _)).trans (mul_le_mul_of_nonneg_right (q2_all _ _ _ _ _) (vF_nn (hX.f e) (hX.b e).nn s))
  · unfold tB fF pF
    rw [cA]
    congr 1
    · refine congrArg List.sum (List.map_congr_left fun f _ => ?_)
      rw [← sumK S.card fun x z => L.FS f e S.card x z * fmV f (32 * go) (celS go).b ((celS go).c e + 2 * (celS go).d e) ((celS go).o go e) x z (q - S.card), mul_sum]
      exact sum_congr rfl fun k _ => by ring
    · rw [← sumK S.card fun x z => L.PS e S.card x z * prV (X.P e x) (X.P e z) (32 * go) (2 * (celS go).b + 2 * (celS go).d e + (celS go).o go e) (celS go).b ((celS go).d e) ((celS go).c e) (q - S.card), mul_sum]
      exact sum_congr rfl fun k _ => by ring

/-! ### Relations M and P2 -/
/-- Weight `κ` for class 5. -/
def w5 (κ : ℚ) : Fin 8 → ℚ := ![1, 1, 1, 1, 1, κ, 1, 1]
theorem w5_prod (cl : Own1 n → Fin 8) [NeZero n] (κ : ℚ) (S : Finset I) (P : I → Own1 n) : κ ^ nc cl S P 5 = ∏ i ∈ S, w5 κ (cl (P i)) := by rw [nc_prod cl (w5 κ)]; simp [w5]
theorem celM {t t' : Own1 (go * 2)} (j : Fin 8) : (fib (clM t t') j ∩ Ec t.1 t'.1).card =
    (go - if t.1 = t'.1 then 1 else if t'.1.val % 2 = t.1.val % 2 then 2 else 1) * (univ.filter fun x => cm true t.2 x = j).card +
    (go - if t'.1.val % 2 = t.1.val % 2 then 0 else 1) * (univ.filter fun x => cm false t.2 x = j).card := by
  rw [cellE (clM t t') (Ec t.1 t'.1) (univ \ {t.1, t'.1}) (mem_Ec _ _) t.1 (fun s x => cm s t.2 x) ?_ j, (parV t.1 t'.1).1, (parV t.1 t'.1).2]
  intro c hc
  simp only [mem_sdiff, mem_univ, true_and, mem_insert, mem_singleton, not_or] at hc
  rw [clM, if_neg fun h => hc.1 (by rw [h]), if_neg fun h => hc.2 (by rw [h])]
theorem cardE (u u' : Fin (go * 2)) : ((Ec u u').card : ℚ) = 32 * go - 16 * ({u, u'} : Finset (Fin (go * 2))).card := by
  have : Ec u u' = (univ \ {u, u'}) ×ˢ univ := by ext c; rw [mem_Ec]; simp
  rw [this, card_product, card_sdiff_of_subset (subset_univ _), Nat.cast_mul, Nat.cast_sub (card_le_card (subset_univ _))]
  simp; ring

theorem diagM [NeZero (go * 2)] (h2 : 2 ≤ go) {q : ℕ} (hI : Fintype.card I = q) {κ : ℚ} {M : Tab} (hM : HClo q κ M) {Θ : (I → Own1 (go * 2)) → ℚ} (u : Fin (go * 2)) (l : L16)
    (hΘ : ∀ P, Θ P ≤ M (s1A P (u, l)) (s1B P (u, l)) (s1H P (u, l))) {a b : Fin g} {T : ℕ → ℕ → ℚ}
    (hT : ∀ (S : Finset I) (x : ℕ), x ≤ S.card → umean (S → L16) (fun r => if hs univ {l} r = x then q2 a b l l r * ∏ i, wt 0 1 κ 1 (dx l (r i)) else 0) ≤ T S.card x) :
    umean (I → Own1 (go * 2)) (fun P => cv2 P (u, a) (u, b) l l * Θ P) ≤ bin1 q (dB q (go * 2) T (mF go M)) := by
  set cl := clM (u, l) (u, l) with hcl
  have k0 : 0 ≤ κ := zero_le_one.trans hM.k1
  have h0 : ∀ x, cl (u, x) = 0 ↔ x ∈ ({l} : Finset L16) := fun x => by
    simp only [hcl, clM, cm, mem_singleton, Prod.mk.injEq, true_and]; split_ifs <;> simp_all
  have h1 : ∀ c, cl c ≠ 1 := fun c => by simp only [hcl, clM, cm]; split_ifs <;> simp_all
  have h2' : ∀ x, cl (u, x) = 2 ↔ x ∈ (∅ : Finset L16) := fun x => by
    simp only [hcl, clM, cm, Prod.mk.injEq, true_and, notMem_empty, iff_false]; split_ifs <;> simp_all
  have hE : ∀ c ∈ Ec u u, cl c ≠ 0 ∧ cl c ≠ 1 := fun c hc => by
    simp only [Ec, Wc, mem_compl, mem_union, mem_filter, mem_univ, true_and, not_or] at hc
    refine ⟨?_, h1 c⟩
    simp only [hcl, clM, cm]
    rw [if_neg fun h => hc.1 (by rw [h]), if_neg fun h => hc.2 (by rw [h])]
    split_ifs <;> simp
  have hw : ∀ x, w5 κ (cl (u, x)) = wt 0 1 κ 1 (dx l x) := fun x => by
    rw [wt0_dx]; simp only [hcl, clM, cm, Prod.mk.injEq, true_and]; split_ifs <;> simp_all [w5]
  have key := cond1 u (fun P => cv2 P (u, a) (u, b) l l * Θ P) (dB q (go * 2) T (mF go M)) fun S => ?_
  · rwa [hI] at key
  have cZ := Fintype.card_coe S
  let c : (I → Own1 (go * 2)) → ℚ := fun P => inC (Wc u) S P * q2 a b l l (lf S P)
  have D := diagX hI (cl := cl) (E := Ec u u) hE (U := S) (c := c) (X := Θ) (fun P => mul_nonneg (inC_nn _ _ _) (q2_nonneg _ _ _ _ _))
    (fun P P' h => by simp only [c, inC_dep _ S P P' h, lf_dep S P P' h]) (fun P hP => by rw [nc_lf h2' (inC_ne (left_ne_zero_of_mul hP)), hs_empty]) (K := range (S.card + 1) ×ˢ {0})
    (fun P _ => by
      have := hs_le S (fib cl 0) P
      simp only [mem_product, mem_range, mem_singleton]
      exact ⟨Nat.lt_succ_of_le this, nc_zero h1 S P⟩)
    (fun k hk => by simp only [mem_product, mem_range, mem_singleton] at hk; omega) (G := fun x _ b h => M x b h) k0 (fun x z b h hq => hM.nn _ _ _ (by omega)) (fun x z b h hq => hM.clo _ _ _ (by omega))
    (fun P _ => by
      obtain ⟨a1, _, a3, a4⟩ := stM (t := (u, l)) (t' := (u, l)) ⟨rfl, rfl⟩ P
      have z := nc_zero h1 univ P
      simp only [← hcl] at a1 a3 a4
      have g1 := card1G P (u, l)
      have := hΘ P
      rwa [a1, a4, show s1B P (u, l) = nc cl univ P 2 by omega] at this)
    (J := fun k => (1 / (go * 2 : ℕ)) ^ S.card * T S.card k.1)
    (fun k hk => by
      simp only [mem_product, mem_range, mem_singleton] at hk
      simp only [w5_prod]
      refine (own1J h0 (Q := ∅) (fun x => by simp [h1]) hw S (q2 a b l l) k).trans_le (mul_le_mul_of_nonneg_left (le_trans (le_of_eq (umean_congr fun r => ?_)) (hT S k.1 (by omega))) (by positivity))
      simp only [Prod.ext_iff, hs_empty, hk.2, and_true])
  have g1 : (1 : ℕ) ≤ go := by omega
  have e2 : ((fib cl 2 ∩ Ec u u).card : ℚ) = go - 1 := by
    have := celM (t := (u, l)) (t' := (u, l)) 2
    rw [(cnt_m _ _).1, (cnt_m _ _).2] at this
    rw [this]; simp [Nat.cast_sub g1]
  have e5 : ((fib cl 5 ∩ Ec u u).card : ℚ) = 7 * go - 3 := by
    have := celM (t := (u, l)) (t' := (u, l)) 5
    rw [(cnt_m _ _).1, (cnt_m _ _).2] at this
    rw [this]; simp [Nat.cast_sub g1]; ring
  rw [e2, e5, cardE, cA, sum_product] at D
  simp only [sum_singleton, pair_eq_singleton, card_singleton, Nat.cast_one, mul_one] at D
  refine le_trans (le_of_eq (umean_congr fun P => ?_)) (D.trans_eq ?_)
  · simp only [c]
    rw [Ec_self, mul_assoc, mul_assoc]
    refine inC_congr fun p1 => ?_
    rw [mul_left_comm (q2 a b l l (lf S P))]
    refine inC_congr fun p2 => ?_
    rw [cv2_one p1 (out1 (by rw [Ec_self]; exact p2)) a b l l]
  · unfold dB mF
    rw [mul_sum]
    exact sum_congr rfl fun x _ => by ring

theorem diagU [NeZero (go * 2)] (h2 : 2 ≤ go) {q : ℕ} (hI : Fintype.card I = q) {X : R1T} (hX : X.Ok q) {Φ : (I → Own1 (go * 2)) → Own1 (go * 2) → Own1 (go * 2) → ℚ}
    {Ψ : (I → Own1 (go * 2)) → Own1 (go * 2) → ℚ} (hV : Val1 q X Φ Ψ) {L : R0T} (hL : L.Ok q X) {u u' : Fin (go * 2)} (hu : u ≠ u') (hp : u'.val % 2 = u.val % 2) (l : L16) (a b : Fin g) :
    umean (I → Own1 (go * 2)) (fun P => cv2 P (u, a) (u', b) l l * Φ P (u, l) (u', l)) ≤ bin2 q (pB q (go * 2) (Lg g L.KU) (uF go X.U)) := by
  set cl := clM (u, l) (u', l) with hcl
  have k0 := hX.ku
  have h0 : ∀ x, cl (u, x) = 0 ↔ x ∈ ({l} : Finset L16) := fun x => by
    simp only [hcl, clM, cm, mem_singleton, Prod.mk.injEq, true_and]; split_ifs <;> simp_all
  have h1 : ∀ x, cl (u, x) ≠ 1 := fun x => by simp only [hcl, clM, cm, Prod.mk.injEq, hu, false_and, if_false]; split_ifs <;> simp
  have h0' : ∀ x, cl (u', x) ≠ 0 := fun x => by simp only [hcl, clM, cm, Prod.mk.injEq, hu.symm, false_and, if_false]; split_ifs <;> simp
  have h1' : ∀ x, cl (u', x) = 1 ↔ x ∈ ({l} : Finset L16) := fun x => by
    simp only [hcl, clM, cm, mem_singleton, Prod.mk.injEq, hu.symm, false_and, if_false, true_and]; split_ifs <;> simp_all
  have h2' : ∀ x, cl (u, x) = 2 ↔ x ∈ (∅ : Finset L16) := fun x => by
    simp only [hcl, clM, cm, Prod.mk.injEq, hu, false_and, if_false, true_and, notMem_empty, iff_false]; split_ifs <;> simp_all
  have h2'' : ∀ x, cl (u', x) = 2 ↔ x ∈ (∅ : Finset L16) := fun x => by
    simp only [hcl, clM, cm, Prod.mk.injEq, hu.symm, false_and, if_false, true_and, notMem_empty, iff_false]; split_ifs <;> simp_all
  have hE : ∀ c ∈ Ec u u', cl c ≠ 0 ∧ cl c ≠ 1 := fun c hc => by
    simp only [Ec, Wc, mem_compl, mem_union, mem_filter, mem_univ, true_and, not_or] at hc
    simp only [hcl, clM, cm]
    rw [if_neg fun h => hc.1 (by rw [h]), if_neg fun h => hc.2 (by rw [h])]
    split_ifs <;> simp
  have hw : ∀ x, w5 X.kU (cl (u, x)) = wt 0 1 X.kU 1 (dx l x) := fun x => by
    rw [wt0_dx]; simp only [hcl, clM, cm, Prod.mk.injEq, hu, false_and, if_false, true_and]; split_ifs <;> simp_all [w5]
  have hw' : ∀ x, w5 X.kU (cl (u', x)) = wt 0 1 X.kU 1 (dx l x) := fun x => by
    rw [wt0_dx]; simp only [hcl, clM, cm, Prod.mk.injEq, hu.symm, false_and, if_false, true_and]; split_ifs <;> simp_all [w5]
  have w0 : ∀ j, 0 ≤ w5 X.kU j := fun j => by fin_cases j <;> simp [w5, k0]
  have key := cond2 hu (fun P => cv2 P (u, a) (u', b) l l * Φ P (u, l) (u', l)) (pB q (go * 2) (Lg g L.KU) (uF go X.U)) fun S S' d => ?_
  · rwa [hI] at key
  have cU : (S ∪ S').card = S.card + S'.card := card_union_of_disjoint d
  have cq : S.card + S'.card ≤ q := by rw [← cU, ← hI]; exact card_le_univ _
  let c : (I → Own1 (go * 2)) → ℚ := fun P => inC (Wc u) S P * inC (Wc u') S' P * (q1 a l (lf S P) * q1 b l (lf S' P))
  have un : ∀ P j, nc cl (S ∪ S') P j = nc cl S P j + nc cl S' P j := fun P j => hs_union d _ P
  have D := diagX hI (cl := cl) (E := Ec u u') hE (U := S ∪ S') (c := c) (X := fun P => Φ P (u, l) (u', l))
    (fun P => mul_nonneg (mul_nonneg (inC_nn _ _ _) (inC_nn _ _ _)) (mul_nonneg (q1_nonneg _ _ _) (q1_nonneg _ _ _)))
    (fun P P' h => by
      have e1 : ∀ i ∈ S, P i = P' i := fun i hi => h i (mem_union_left _ hi)
      have e2 : ∀ i ∈ S', P i = P' i := fun i hi => h i (mem_union_right _ hi)
      simp only [c, inC_dep _ S P P' e1, inC_dep _ S' P P' e2, lf_dep S P P' e1, lf_dep S' P P' e2])
    (fun P hP => by
      have l1 := left_ne_zero_of_mul hP
      rw [un, nc_lf h2' (inC_ne (left_ne_zero_of_mul l1)), nc_lf h2'' (inC_ne (right_ne_zero_of_mul l1)), hs_empty, hs_empty]) (K := range (S.card + 1) ×ˢ range (S'.card + 1))
    (fun P hP => by
      have l1 := left_ne_zero_of_mul hP
      have p1 := inC_ne (left_ne_zero_of_mul l1)
      have p2 := inC_ne (right_ne_zero_of_mul l1)
      rw [un, un, nc_lf h0 p1, nc_lf h1' p2, nc_lf (j := 1) (Q := ∅) (fun x => by simp [h1 x]) p1, nc_lf (j := 0) (Q := ∅) (fun x => by simp [h0' x]) p2, hs_empty, hs_empty, add_zero, zero_add]
      have b1 := hs_le univ {l} (lf S P)
      have b2 := hs_le univ {l} (lf S' P)
      rw [card_univ, Fintype.card_coe] at b1 b2
      simp only [mem_product, mem_range]; omega)
    (fun k hk => by simp only [mem_product, mem_range] at hk; omega) k0 hX.u0 hX.uc
    (fun P _ => by
      have hg : u.val % 2 = u'.val % 2 ∧ l = l := ⟨hp.symm, rfl⟩
      have hne : ((u, l) : Own1 (go * 2)) ≠ (u', l) := fun h => hu (congrArg Prod.fst h)
      obtain ⟨a1, a2, a3, a4⟩ := stM (t := (u, l)) (t' := (u', l)) hg P
      have := hV.u P (u, l) (u', l) hg hne
      rwa [a1, a2 hne, a3, a4, show nc (clM (u, l) (u', l)) univ P 0 + nc (clM (u, l) (u', l)) univ P 1 + nc (clM (u, l) (u', l)) univ P 2 - nc (clM (u, l) (u', l)) univ P 0 -
        nc (clM (u, l) (u', l)) univ P 1 = nc (clM (u, l) (u', l)) univ P 2 by omega] at this)
    (J := fun k => (1 / (go * 2 : ℕ)) ^ (S.card + S'.card) * (Lg g L.KU S.card k.1 * Lg g L.KU S'.card k.2))
    (fun k hk => by simp only [w5_prod]; exact own2J h0 h1 h0' h1' w0 hw hw' hL.ku d cq a b hk)
  have e2 : ((fib cl 2 ∩ Ec u u').card : ℚ) = go - 2 := by
    have := celM (t := (u, l)) (t' := (u', l)) 2
    rw [(cnt_m _ _).1, (cnt_m _ _).2] at this
    rw [this]; simp [Nat.cast_sub h2, hu, hp]
  have e5 : ((fib cl 5 ∩ Ec u u').card : ℚ) = 7 * go - 6 := by
    have := celM (t := (u, l)) (t' := (u', l)) 5
    rw [(cnt_m _ _).1, (cnt_m _ _).2] at this
    rw [this]; simp [Nat.cast_sub h2, hu, hp]; ring
  rw [e2, e5, cardE, cA, card_pair hu] at D
  refine le_trans (le_of_eq (umean_congr fun P => ?_)) (D.trans_eq ?_)
  · simp only [c]
    change inC (Wc u) S P * inC (Wc u') S' P * inC (Ec u u') (S ∪ S')ᶜ P * _ = _
    rw [inC_eq, inC_eq, inC_eq]
    by_cases p1 : ∀ i ∈ S, P i ∈ Wc u
    · by_cases p2 : ∀ i ∈ S', P i ∈ Wc u'
      · by_cases p3 : ∀ i ∈ (S ∪ S')ᶜ, P i ∈ Ec u u'
        · have dW : ∀ x, x ∈ Wc u → x ∉ Wc u' := fun x h h' => hu ((mem_filter.mp h).2.symm.trans (mem_filter.mp h').2)
          have r : ∀ i, i ∉ S → i ∉ S' → P i ∉ Wc u ∧ P i ∉ Wc u' := fun i h1 h2 => by simpa [Ec] using p3 i (by simp [h1, h2])
          rw [cv2_two d p1 (fun i hi => by
            by_cases h : i ∈ S'
            · exact fun h' => dW _ h' (p2 i h)
            · exact (r i hi h).1) p2 (fun i hi => by
            by_cases h : i ∈ S
            · exact dW _ (p1 i h)
            · exact (r i h hi).2) a b l l, if_pos p1, if_pos p2, if_pos p3]; ring
        · rw [if_neg p3]; ring
      · rw [if_neg p2]; ring
    · rw [if_neg p1]; ring
  · unfold pB uF
    rw [cU, ← Nat.sub_sub, sum_product, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun z _ => ?_
    rw [show (16 * (2 : ℕ) : ℚ) = 32 by norm_num]; ring

/-! ### The whole round -/
theorem sumdx (l : L16) (G : L16 → ℚ) : ∑ m, G (dx l m) = ∑ e, G e := Equiv.sum_comp (Involutive.toPerm (dx l) (dx_inv l)) G
theorem sumdx' (l : L16) (G : L16 → ℚ) : ∑ m ∈ univ.erase l, G (dx l m) = ∑ e ∈ univ.erase 0, G e := by
  have h := sumdx l G
  rw [← add_sum_erase _ _ (mem_univ l), ← add_sum_erase _ _ (mem_univ (0 : L16)), (dx0 l l).mpr rfl] at h
  exact add_left_cancel h
theorem sum_grp (u : Fin (go * 2)) (A B C : ℚ) : ∑ w : Fin (go * 2), (if w = u then A else if w.val % 2 = u.val % 2 then B else C) = A + (go - 1) * B + go * C := by
  have e : ∀ w : Fin (go * 2), (if w = u then A else if w.val % 2 = u.val % 2 then B else C) = (if w = u then A - B else 0) + (if w.val % 2 = u.val % 2 then B else 0) + if w.val % 2 = 1 - u.val % 2 then C else 0 := fun w => by
    by_cases h : w = u
    · subst h; simp; omega
    · by_cases h' : w.val % 2 = u.val % 2
      · simp [h, h']; omega
      · rw [if_neg h, if_neg h', if_neg h, if_neg h', if_pos (by omega)]; ring
  rw [sum_congr rfl fun w _ => e w, sum_add_distrib, sum_add_distrib, sum_ite_eq' univ u, ← sum_filter, ← sum_filter, sum_const, sum_const, par_card go _ (by omega), par_card go _ (by omega)]
  simp; ring

/-- **Round 0.** The pair sum of one load is at most `r0B`, for `2 go` groups of `g` first owners. -/
theorem r0_bound (h2 : 2 ≤ go) (hg : 1 ≤ g) {q : ℕ} (hI : Fintype.card I = q) {X : R1T} (hX : X.Ok q) {L : R0T} (hL : L.Ok q X) {Φ : (I → Own1 (go * 2)) → Own1 (go * 2) → Own1 (go * 2) → ℚ}
    {Ψ : (I → Own1 (go * 2)) → Own1 (go * 2) → ℚ} (hV : Val1 q X Φ Ψ) : pairRound0 g Φ Ψ ≤ r0B q go g X L := by
  have nz : NeZero (go * 2) := ⟨by omega⟩
  have nzg : NeZero g := ⟨by omega⟩
  rw [round0_eq]
  refine (umean_mono fun t => (umean_mono fun l => ?_).trans_eq (umean_const L16 (r0B q go g X L))).trans_eq (umean_const _ _)
  obtain ⟨u, a⟩ := t
  set D1 := bin1 q (dB q (go * 2) (Lg g L.K2) (mF go X.MO))
  set D2 := bin1 q (dB q (go * 2) (Lj g L.J) (mF go X.MT))
  set Sf := ∑ e ∈ univ.erase 0, selfE q go X L e
  set Pp := bin2 q (pB q (go * 2) (Lg g L.KU) (uF go X.U)) + ∑ e ∈ univ.erase 0, pairE q go g X (celP go) L.FP L.PP e
  set Qq := ∑ e, pairE q go g X (celQ go) L.FQ L.PQ e
  have one : ∀ t' : Own0 (go * 2) g, ∑ m : L16, umean (I → Own1 (go * 2)) (fun P => cv2 P (u, a) t' l m * if t' = (u, a) ∧ m = l then Ψ P (nx0 (u, a) l) else Φ P (nx0 (u, a) l) (nx0 t' m)) ≤
      if t'.1 = u then (if t'.2 = a then D1 else D2) + Sf else if t'.1.val % 2 = u.val % 2 then Pp else Qq := fun ⟨u', b⟩ => by
    by_cases hu : u' = u
    · subst hu
      rw [if_pos rfl, ← add_sum_erase _ _ (mem_univ l), show Sf = _ from (sumdx' l (selfE q go X L)).symm]
      refine add_le_add ?_ (sum_le_sum fun m hm => ?_)
      · by_cases hb : b = a
        · subst hb
          simp only [and_self, if_true]
          exact diagM h2 hI hX.o u' l (fun P => hV.o P _) fun S x hx => by
            have c := Fintype.card_coe S
            have := law2 (Z := S) hL.k2 b l (x := x) (by rw [c, ← hI]; exact card_le_univ _) (by omega)
            rwa [c] at this
        · simp only [Prod.mk.injEq, hb, and_false, false_and, if_false]
          exact diagM h2 hI hX.m u' l (fun P => hV.m P _) fun S x hx => by
            have c := Fintype.card_coe S
            have := lawJ (Z := S) hL.j (Ne.symm hb) l (x := x) (by rw [c, ← hI]; exact card_le_univ _) (by omega)
            rwa [c] at this
      · have hm' := (mem_erase.mp hm).1
        simp only [hm', and_false, if_false]
        exact selfG h2 hI hX hV hL u' (Ne.symm hm') a b
    · rw [if_neg hu]
      simp only [Prod.mk.injEq, hu, false_and, if_false]
      by_cases hp : u'.val % 2 = u.val % 2
      · rw [if_pos hp, ← add_sum_erase _ _ (mem_univ l), show Pp = bin2 q (pB q (go * 2) (Lg g L.KU) (uF go X.U)) + _ from
          congrArg _ (sumdx' l (pairE q go g X (celP go) L.FP L.PP)).symm]
        refine add_le_add (diagU h2 hI hX hV hL (Ne.symm hu) hp l a b) (sum_le_sum fun m hm => ?_)
        have hm' := (mem_erase.mp hm).1
        have e0 : dx l m ≠ 0 := fun h => hm' ((dx0 l m).mp h)
        refine farG hI hX hV (Ne.symm hu) (fun h => hm' h.2.symm) (celP_ok h2 (Ne.symm hu) hp (Ne.symm hm')) (wf := fun f => wt (dx l m) f.k f.t f.v) (wp := wt (dx l m) X.kb (X.kk (dx l m)) 1)
          (fun f x => ?_) (fun f x => ?_) (fun x => ?_) (fun x => ?_) (hL.fp _ e0) (hL.pp _ e0) a b
        · rw [wt_dx]; simp only [clF, ca, Prod.mk.injEq, Ne.symm hu, false_and, if_false, true_and, decide_true, hp]
          split_ifs <;> simp_all [wF]
        · rw [dx_comm l m, wt_dx]; simp only [clF, ca, Prod.mk.injEq, hu, false_and, if_false, true_and, decide_true, hp]
          split_ifs <;> simp_all [wF]
        · rw [wt_dx]; simp only [clF, ca, R1T.kk, dx4, Prod.mk.injEq, Ne.symm hu, false_and, if_false, true_and, decide_true, hp, eq_comm (a := m.val % 4)]
          split_ifs <;> simp_all [wP]
        · rw [dx_comm l m, wt_dx]; simp only [clF, ca, R1T.kk, dx4, Prod.mk.injEq, hu, false_and, if_false, true_and, decide_true, hp, eq_comm (a := m.val % 4)]
          split_ifs <;> simp_all [wP]
      · rw [if_neg hp, show Qq = _ from (sumdx l (pairE q go g X (celQ go) L.FQ L.PQ)).symm]
        refine sum_le_sum fun m _ => ?_
        refine farG hI hX hV (Ne.symm hu) (fun h => hp h.1.symm) (celQ_ok h2 hp l m) (wf := fun f => wt (dx l m) f.t f.t f.v) (wp := wt (dx l m) (X.kk (dx l m)) (X.kk (dx l m)) 1)
          (fun f x => ?_) (fun f x => ?_) (fun x => ?_) (fun x => ?_) (hL.fq _) (hL.pq _) a b
        · rw [wt_dx]; simp only [clF, ca, Prod.mk.injEq, Ne.symm hu, false_and, if_false, true_and, decide_true, Ne.symm hp]
          split_ifs <;> simp_all [wF]
        · rw [dx_comm l m, wt_dx]; simp only [clF, ca, Prod.mk.injEq, hu, false_and, if_false, true_and, decide_true, hp]
          split_ifs <;> simp_all [wF]
        · rw [wt_dx]; simp only [clF, ca, R1T.kk, dx4, Prod.mk.injEq, Ne.symm hu, false_and, if_false, true_and, decide_true, Ne.symm hp, eq_comm (a := m.val % 4)]
          split_ifs <;> simp_all [wP]
        · rw [dx_comm l m, wt_dx]; simp only [clF, ca, R1T.kk, dx4, Prod.mk.injEq, hu, false_and, if_false, true_and, decide_true, hp, eq_comm (a := m.val % 4)]
          split_ifs <;> simp_all [wP]
  refine (sum_le_sum fun t' _ => one t').trans_eq ?_
  rw [Fintype.sum_prod_type]
  have inner : ∀ w : Fin (go * 2), ∑ b : Fin g, (if w = u then (if b = a then D1 else D2) + Sf else if w.val % 2 = u.val % 2 then Pp else Qq) =
      if w = u then D1 + (g - 1) * D2 + g * Sf else if w.val % 2 = u.val % 2 then g * Pp else g * Qq := fun w => by
    split_ifs
    · have e : ∀ b : Fin g, (if b = a then D1 else D2) + Sf = (if b = a then D1 - D2 else 0) + (D2 + Sf) := fun b => by split_ifs <;> ring
      rw [sum_congr rfl fun b _ => e b, sum_add_distrib, sum_ite_eq' univ a]; simp; ring
    · simp
    · simp
  rw [sum_congr rfl fun w _ => inner w, sum_grp]
  unfold r0B
  ring
end P512S
