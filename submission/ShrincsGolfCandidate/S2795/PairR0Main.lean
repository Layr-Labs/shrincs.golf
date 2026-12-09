import ShrincsGolfCandidate.S2795.PairR0Two
/-! Round 0: the relations and the whole round. -/
namespace P512S
set_option linter.unusedSectionVars false
open ShrincsGolfCandidate.M167_2832.OccFirewall (umean umean_const umean_mono umean_nonneg umean_congr umean_mul_left
  umean_mul_right umean_sum umean_prod umean_equiv umean_add)
open Finset Function
variable {I : Type} [Fintype I] [DecidableEq I] {n g go : ℕ}

/-! ### Values after the round by class counts -/
def vF (fs : List Fm0) (P : Tab) (N : Fin 8 → ℕ) : ℚ := (fs.map fun f => f.V (N 0) (N 2) (N 1) (N 3) * f.t ^ (N 4 + N 5 + N 6) * f.v ^ N 7).sum + P (N 0) (N 2) (N 5 + N 4) * P (N 1) (N 3) (N 6 + N 4)

theorem vF_nn {q : ℕ} {fs : List Fm0} {P : Tab} (hf : ∀ f ∈ fs, f.Ok q) (hP : ∀ a b h, a + b + h ≤ q → 0 ≤ P a b h) {N : Fin 8 → ℕ}
    (h : N 0 + N 1 + N 2 + N 3 + N 4 + N 5 + N 6 + N 7 = q) : 0 ≤ vF fs P N := by
  refine add_nonneg (List.sum_nonneg fun x hx => ?_) (mul_nonneg (hP _ _ _ (by omega)) (hP _ _ _ (by omega)))
  obtain ⟨f, hfm, rfl⟩ := List.mem_map.mp hx
  have ok := hf f hfm
  exact mul_nonneg (mul_nonneg (ok.V0 _ _ _ _ (by omega)) (pow_nonneg ok.t0 _)) (pow_nonneg ok.v0 _)

theorem val_F [NeZero n] {q : ℕ} (hI : Fintype.card I = q) {X : R1T} {Φ : (I → Own1 n) → Own1 n → Own1 n → ℚ} {Ψ : (I → Own1 n) → Own1 n → ℚ} (hV : Val1 q X Φ Ψ) {t t' : Own1 n}
    (hg : ¬ (t.1.val % 2 = t'.1.val % 2 ∧ t.2 = t'.2)) (p : I → Own1 n) : Φ p t t' ≤ vF (X.fs (dx t.2 t'.2)) (X.P (dx t.2 t'.2)) (nc (clF t t') univ p) := by
  obtain ⟨a1, a2, a3, a4⟩ := stF hg p
  have s := nc_sum (clF t t') univ p
  rw [card_univ, hI] at s
  have b1 : s1B p t = nc (clF t t') univ p 2 := by have := card1G p t; omega
  have b2 : s1B p t' = nc (clF t t') univ p 3 := by have := card1G p t'; omega
  unfold vF R1T.fs R1T.P
  by_cases h : t.2.val % 4 = t'.2.val % 4
  · obtain ⟨c1, c5, c6⟩ := stH hg h p
    have := hV.h p t t' h hg
    rw [a1, a2, a3, a4, b1, b2, c1, show nc (clF t t') univ p 0 + nc (clF t t') univ p 1 + nc (clF t t') univ p 2 + nc (clF t t') univ p 3 + nc (clF t t') univ p 4 -
      (nc (clF t t') univ p 0 + nc (clF t t') univ p 2) - (nc (clF t t') univ p 1 + nc (clF t t') univ p 3) = nc (clF t t') univ p 4 by omega,
      show q - (nc (clF t t') univ p 0 + nc (clF t t') univ p 1 + nc (clF t t') univ p 2 + nc (clF t t') univ p 3 + nc (clF t t') univ p 4) = nc (clF t t') univ p 7 by omega] at this
    rw [if_pos ((dx4 _ _).mpr h.symm), if_pos ((dx4 _ _).mpr h.symm), c5, c6]
    simpa using this
  · obtain ⟨c1, c2, c4⟩ := stD h p
    have := hV.d p t t' h
    have l1 := card1L p t
    have l2 := card1L p t'
    rw [a1, a2, b1, b2, show s1H p t = nc (clF t t') univ p 5 by omega, show s1H p t' = nc (clF t t') univ p 6 by omega, c1, c2,
      show q - (nc (clF t t') univ p 0 + nc (clF t t') univ p 2 + nc (clF t t') univ p 5) - (nc (clF t t') univ p 1 + nc (clF t t') univ p 3 + nc (clF t t') univ p 6) = nc (clF t t') univ p 7 by omega] at this
    rw [if_neg fun h' => h ((dx4 _ _).mp h').symm, if_neg fun h' => h ((dx4 _ _).mp h').symm, c4]
    simpa using this

/-! ### Linearity of the sums over the group sizes -/
theorem bin1_add (q : ℕ) (B B' : ℕ → ℚ) : bin1 q (fun N => B N + B' N) = bin1 q B + bin1 q B' := by unfold bin1; simp only [mul_add, sum_add_distrib]
theorem bin1_list {α : Type} (q : ℕ) (L : List α) (B : α → ℕ → ℚ) : bin1 q (fun N => (L.map fun a => B a N).sum) = (L.map fun a => bin1 q (B a)).sum := by
  induction L with
  | nil => simp [bin1]
  | cons a L ih => simp only [List.map_cons, List.sum_cons]; rw [bin1_add, ih]
theorem bin2_add (q : ℕ) (B B' : ℕ → ℕ → ℚ) : bin2 q (fun N M => B N M + B' N M) = bin2 q B + bin2 q B' := by unfold bin2; simp only [mul_add, sum_add_distrib]
theorem bin2_list {α : Type} (q : ℕ) (L : List α) (B : α → ℕ → ℕ → ℚ) : bin2 q (fun N M => (L.map fun a => B a N M).sum) = (L.map fun a => bin2 q (B a)).sum := by
  induction L with
  | nil => simp [bin2]
  | cons a L ih => simp only [List.map_cons, List.sum_cons]; rw [bin2_add, ih]

theorem cA : (Fintype.card (Own1 (go * 2)) : ℚ) = 32 * go := by simp [Own1, L16]; ring
theorem wF0 {q : ℕ} {f : Fm0} (h : f.Ok q) (j : Fin 8) : 0 ≤ wF f j := by
  have := h.k0; have := h.t0; have := h.v0
  fin_cases j <;> simp [wF, *]
theorem wP0 {kb kh : ℚ} (h : 0 ≤ kb) (h' : 0 ≤ kh) (j : Fin 8) : 0 ≤ wP kb kh j := by
  fin_cases j <;> simp [wP, *]

/-- Nonzero own factor: the group sets are as assumed. -/
theorem inC_ne [NeZero n] {E : Finset (Own1 n)} {S : Finset I} {P : I → Own1 n} (h : inC E S P ≠ 0) : ∀ i ∈ S, P i ∈ E := by
  rw [inC_eq] at h; by_contra c; exact h (if_neg c)
theorem out1 {u : Fin n} {S : Finset I} {P : I → Own1 n} (h : ∀ i ∈ Sᶜ, P i ∈ (Wc u)ᶜ) : ∀ i, i ∉ S → P i ∉ Wc u := fun i hi => by simpa using h i (by simpa using hi)

/-- **Two targets with different first groups and different groups after the round.** `hw`, `hw'`: weights of the own signatures. -/
theorem farG [NeZero (go * 2)] {q : ℕ} (hI : Fintype.card I = q) {X : R1T} (hX : X.Ok q) {Φ : (I → Own1 (go * 2)) → Own1 (go * 2) → Own1 (go * 2) → ℚ} {Ψ : (I → Own1 (go * 2)) → Own1 (go * 2) → ℚ}
    (hV : Val1 q X Φ Ψ) {u u' : Fin (go * 2)} (hu : u ≠ u') {l m : L16} (hg : ¬ (u.val % 2 = u'.val % 2 ∧ l = m)) {C : Cel} (hC : CelOK go C (u, l) (u', m))
    {wf : Fm0 → L16 → ℚ} {wp : L16 → ℚ} (hw : ∀ f x, wF f (clF (u, l) (u', m) (u, x)) = wf f (dx l x)) (hw' : ∀ f x, wF f (clF (u, l) (u', m) (u', x)) = wf f (dx m x))
    (hp : ∀ x, wP X.kb X.kh (clF (u, l) (u', m) (u, x)) = wp (dx l x)) (hp' : ∀ x, wP X.kb X.kh (clF (u, l) (u', m) (u', x)) = wp (dx m x)) {F : Fm0 → L16 → Tb3} {Pt : L16 → Tb3}
    (hF : ∀ f ∈ X.fs (dx l m), T1OK q (wf f) (F f (dx l m))) (hP : T1OK q wp (Pt (dx l m))) (a b : Fin g) :
    umean (I → Own1 (go * 2)) (fun P => cv2 P (u, a) (u', b) l m * Φ P (u, l) (u', m)) ≤ pairE q go g X C F Pt (dx l m) := by
  set e := dx l m with he
  set cl := clF (u, l) (u', m) with hcl
  have h0 : ∀ x, cl (u, x) = 0 ↔ x ∈ ({l} : Finset L16) := fun x => by
    simp only [hcl, clF, ca, mem_singleton, Prod.mk.injEq, true_and]; split_ifs <;> simp_all
  have h1 : ∀ x, cl (u, x) ≠ 1 := fun x => by
    simp only [hcl, clF, ca, Prod.mk.injEq, hu, false_and, if_false]; split_ifs <;> simp
  have h0' : ∀ x, cl (u', x) ≠ 0 := fun x => by
    simp only [hcl, clF, ca, Prod.mk.injEq, hu.symm, false_and, if_false]; split_ifs <;> simp
  have h1' : ∀ x, cl (u', x) = 1 ↔ x ∈ ({m} : Finset L16) := fun x => by
    simp only [hcl, clF, ca, mem_singleton, Prod.mk.injEq, hu.symm, false_and, if_false, true_and]; split_ifs <;> simp_all
  have hE : ∀ c ∈ Ec u u', cl c ≠ 0 ∧ cl c ≠ 1 := fun c hc => by
    simp only [Ec, Wc, mem_compl, mem_union, mem_filter, mem_univ, true_and, not_or] at hc
    simp only [hcl, clF, ca]
    rw [if_neg fun h => hc.1 (by rw [h]), if_neg fun h => hc.2 (by rw [h])]
    split_ifs <;> simp
  have kb0 : 0 ≤ X.kb := zero_le_one.trans (hX.b e).k1
  have kh0 : 0 ≤ X.kh := zero_le_one.trans (hX.h e).k1
  obtain ⟨c2, c3, c4, c5, c6, c7, o0⟩ := hC
  have key := cond2 hu (fun P => cv2 P (u, a) (u', b) l m * Φ P (u, l) (u', m))
    (fun N M => ((X.fs e).map fun f => pB q (go * 2) (Lg g (F f e)) (fF go C e f) N M).sum + pB q (go * 2) (Lg g (Pt e)) (pF go C e (X.P e)) N M) fun S S' d => ?_
  · rw [hI, bin2_add, bin2_list] at key
    exact key
  have cU : (S ∪ S').card = S.card + S'.card := card_union_of_disjoint d
  have cq : S.card + S'.card ≤ q := by rw [← cU, ← hI]; exact card_le_univ _
  let c : (I → Own1 (go * 2)) → ℚ := fun P => inC (Wc u) S P * inC (Wc u') S' P * (q1 a l (lf S P) * q1 b m (lf S' P))
  have c0 : ∀ P, 0 ≤ c P := fun P => mul_nonneg (mul_nonneg (inC_nn _ _ _) (inC_nn _ _ _)) (mul_nonneg (q1_nonneg _ _ _) (q1_nonneg _ _ _))
  have dep : Dep (S ∪ S') c := fun P P' h => by
    have e1 : ∀ i ∈ S, P i = P' i := fun i hi => h i (mem_union_left _ hi)
    have e2 : ∀ i ∈ S', P i = P' i := fun i hi => h i (mem_union_right _ hi)
    simp only [c, inC_dep _ S P P' e1, inC_dep _ S' P P' e2, lf_dep S P P' e1, lf_dep S' P P' e2]
  have M := farX hI (cl := cl) (E := Ec u u') hE c2 c3 c4 c5 c6 c7 o0 (U := S ∪ S') (c := c) (X := fun P => Φ P (u, l) (u', m)) c0 dep (K := range (S.card + 1) ×ˢ range (S'.card + 1))
    (fun P hP => by
      have l1 := left_ne_zero_of_mul hP
      have p1 := inC_ne (left_ne_zero_of_mul l1)
      have p2 := inC_ne (right_ne_zero_of_mul l1)
      have un : ∀ j, nc cl (S ∪ S') P j = nc cl S P j + nc cl S' P j := fun j => hs_union d _ P
      rw [un, un, nc_lf h0 p1, nc_lf h1' p2, nc_lf (j := 1) (Q := ∅) (fun x => by simp [h1 x]) p1, nc_lf (j := 0) (Q := ∅) (fun x => by simp [h0' x]) p2, hs_empty, hs_empty, add_zero, zero_add]
      have b1 := hs_le univ {l} (lf S P)
      have b2 := hs_le univ {m} (lf S' P)
      rw [card_univ, Fintype.card_coe] at b1 b2
      simp only [mem_product, mem_range]; omega)
    (fun k hk => by simp only [mem_product, mem_range] at hk; omega) (hX.f e) (hX.b e) (hX.h e) (fun P _ => val_F hI hV hg P)
    (J := fun f k => (1 / (go * 2 : ℕ)) ^ (S.card + S'.card) * (Lg g (F f e) S.card k.1 * Lg g (F f e) S'.card k.2))
    (JP := fun k => (1 / (go * 2 : ℕ)) ^ (S.card + S'.card) * (Lg g (Pt e) S.card k.1 * Lg g (Pt e) S'.card k.2))
    (fun f hf k hk => own2J h0 h1 h0' h1' (wF0 (hX.f e f hf)) (hw f) (hw' f) (hF f hf) d cq a b hk)
    (fun k hk => own2J h0 h1 h0' h1' (wP0 kb0 kh0) hp hp' hP d cq a b hk)
  refine le_trans (le_of_eq (umean_congr fun P => ?_)) (M.trans_eq ?_)
  · -- coverage on the event
    simp only [c]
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
            · exact (r i h hi).2) a b l m, if_pos p1, if_pos p2, if_pos p3]; ring
        · rw [if_neg p3]; ring
      · rw [if_neg p2]; ring
    · rw [if_neg p1]; ring
  · have cs : q - (S ∪ S').card = q - S.card - S'.card := by rw [cU, Nat.sub_sub]
    unfold pB fF pF
    rw [cA, cs]
    congr 1
    · refine congrArg List.sum (List.map_congr_left fun f _ => ?_)
      rw [sum_product, mul_sum]
      refine sum_congr rfl fun x _ => ?_
      rw [mul_sum]
      exact sum_congr rfl fun z _ => by ring
    · rw [sum_product, mul_sum]
      refine sum_congr rfl fun x _ => ?_
      rw [mul_sum]
      exact sum_congr rfl fun z _ => by ring
end P512S
