import ShrincsGolfCandidate.S2795.PairR1H
/-! Round 1, relation D (other `x mod 4`). -/
namespace P512S
set_option linter.unusedSectionVars false
open ShrincsGolfCandidate.M167_2832.OccFirewall (umean umean_const umean_mono umean_nonneg umean_congr umean_mul_left
  umean_mul_right umean_sum umean_prod umean_equiv umean_add)
open Finset Function
variable {I : Type} [Fintype I] [DecidableEq I] {n : ℕ}

theorem sub8 : ∀ l m : L16, m ≠ l → m ≠ l + 8 → ({m, m + 8} : Finset L16) ⊆ {l, l + 8}ᶜ := by decide

/-- Two targets with disjoint classes `S`, `S'` and common rest `C`: negative association in `C` only. -/
theorem neg5 {q : ℕ} {Y : Tab} (hY : YOk q Y) {S S' C : Finset I} (d1 : Disjoint S S') (d2 : Disjoint (S ∪ S') C) {l m : L16} (h1 : m ≠ l) (h2 : m ≠ l + 8)
    {κ : ℚ} (k0 : 0 ≤ κ) {x z : ℕ} (hx : x + S.card + C.card ≤ q) (hz : z + S'.card + C.card ≤ q) :
    umean (I → L16) (fun r => κ ^ hs S {m, m + 8} r * Zt Y S C l x r * (κ ^ hs S' {l, l + 8} r * Zt Y S' C m z r)) ≤
      umean (I → L16) (fun r => κ ^ hs S {m, m + 8} r * Zt Y S C l x r) * umean (I → L16) (fun r => κ ^ hs S' {l, l + 8} r * Zt Y S' C m z r) := by
  -- the counts of one class, and the mean over `C`
  let ct : Finset I → L16 → L16 → (I → L16) → ℕ × ℕ × ℕ := fun S l m r => (hs S {m, m + 8} r, hs S {l} r, hs S {l + 8} r)
  let ps : ℕ → ℕ × ℕ × ℕ → ℕ → ℚ := fun x a k => κ ^ a.1 * Y x a.2.1 (a.2.2 + k)
  let av : ℕ → L16 → ℕ × ℕ × ℕ → ℚ := fun x l a => umean (I → L16) fun r' => ps x a (hs C {l, l + 8} r')
  have cD : ∀ S l m, Dep S (ct S l m) := fun S l m r r' h => by simp only [ct, hs_dep S _ r r' h]
  have dS : Disjoint S C := disjoint_of_subset_left subset_union_left d2
  have dS' : Disjoint S' C := disjoint_of_subset_left subset_union_right d2
  have e1 : umean (I → L16) (fun r => κ ^ hs S {m, m + 8} r * Zt Y S C l x r) = umean (I → L16) fun r => av x l (ct S l m r) :=
    indep2 (cD S l m) (hs_dep C {l, l + 8}) dS (ps x)
  have e2 : umean (I → L16) (fun r => κ ^ hs S' {l, l + 8} r * Zt Y S' C m z r) = umean (I → L16) fun r => av z m (ct S' m l r) :=
    indep2 (cD S' m l) (hs_dep C {m, m + 8}) dS' (ps z)
  have e3 := indep2 (f := fun r => (ct S l m r, ct S' m l r)) (g := fun r => (hs C {l, l + 8} r, hs C {m, m + 8} r)) (S := S ∪ S') (T := C)
    (fun r r' h => by
      simp only [cD S l m r r' fun i hi => h i (mem_union_left _ hi), cD S' m l r r' fun i hi => h i (mem_union_right _ hi)])
    (fun r r' h => by simp only [hs_dep C _ r r' h]) d2 fun a k => ps x a.1 k.1 * ps z a.2 k.2
  rw [e1, e2, ← indep (S := S) (T := S') ((cD S l m).comp (av x l)) ((cD S' m l).comp (av z m)) d1]
  refine (le_of_eq e3).trans (umean_mono fun r => ?_)
  have up : ∀ (S : Finset I) (x : ℕ) (l m : L16) (P : Finset L16), x + S.card + C.card ≤ q → {l, l + 8} ⊆ P →
      Up P fun r' : I → L16 => ps x (ct S l m r) (hs C {l, l + 8} r') := fun S x l m P hq hP r' i a b hb => by
    have b1 := hs_le S {l, l + 8} r
    have b2 := hs_le C {l, l + 8} (update r' i a)
    rw [hs_pair] at b1
    exact mul_le_mul_of_nonneg_left (y_mono hY x le_rfl (Nat.add_le_add_left (hs_up C _ r' i a b fun h => hb (hP h)) _) (by simp only [ct]; omega)) (by positivity)
  exact na {l, l + 8} C ((hs_dep C _).comp _) ((hs_dep C _).comp _) (up S x l m _ hx subset_rfl) (up S' z m l _ hz (sub8 l m h1 h2))

/-- **Relation D.** Two targets with different `x mod 4`. -/
theorem r1_D {q : ℕ} (hI : Fintype.card I = q) {kh : ℚ} {gs : List Fam} {Y P : Tab} {Φ : (I → Owner) → Owner → Owner → ℚ}
    (hgs : ∀ g ∈ gs, g.Ok q) (hY : YOk q Y) (hh : HClo q kh Y) (m1 : M1OK q Φ (m1B gs)) (d : D0OK q Φ fun a b h a' b' h' _ => Y a b h * Y a' b' h')
    {KF : Fam → Tb3} {KD : L16 → Tb3} (hKF : ∀ g ∈ gs, KWOK q g.e1 g.e0 (KF g)) (hKD : KPOK q kh kh KD) (hP : PrOK q ((12 + 2 * kh) / 16) KD Y P)
    (p : I → Own1 n) (t t' : Own1 n) (ht : t.2.val % 4 ≠ t'.2.val % 4) :
    pairRound1 Φ p t t' ≤ dV gs KF P (s1A p t) (s1B p t) (s1H p t) (s1A p t') (s1B p t') (s1H p t') (q - (c1L p t).card - (c1L p t').card) := by
  have hne : t ≠ t' := fun e => ht (by rw [e])
  have dL : Disjoint (c1L p t) (c1L p t') := by
    rw [disjoint_left]; intro i; rw [m1L, m1L]; intro a b; exact ht (a.symm.trans b)
  have s1 := c1G_sub p t
  have s2 := c1G_sub p t'
  have g1 := card1G p t
  have g2 := card1G p t'
  have l1 := card1L p t
  have l2 := card1L p t'
  have cH : (c1L p t \ c1G p t).card = s1H p t := card_sdiff_of_subset s1
  have cH' : (c1L p t' \ c1G p t').card = s1H p t' := card_sdiff_of_subset s2
  let C := (c1L p t ∪ c1L p t')ᶜ
  have cC : C.card = q - (c1L p t).card - (c1L p t').card := by
    simp only [C]; rw [card_compl, hI, card_union_of_disjoint dL, Nat.sub_sub]
  have cq : (c1L p t).card + (c1L p t').card ≤ q := by rw [← card_union_of_disjoint dL, ← hI]; exact card_le_univ _
  have al : ∀ (P : Finset L16) r, hs univ P r = hs (c1G p t) P r + hs (c1L p t \ c1G p t) P r + (hs (c1G p t') P r + hs (c1L p t' \ c1G p t') P r) + hs C P r := fun P r => by
    rw [← compl_hs s1, ← compl_hs s2, ← hs_union dL, ← hs_union disjoint_compl_right, union_compl]
  have co : ∀ (P : Finset L16) r, hs (c1L p t)ᶜ P r = hs (c1G p t') P r + hs (c1L p t' \ c1G p t') P r + hs C P r := fun P r => by
    have a := compl_hs (subset_univ (c1L p t)) P r
    rw [← compl_eq_univ_sdiff, al, compl_hs s1 P r] at a; omega
  have co' : ∀ (P : Finset L16) r, hs (c1L p t')ᶜ P r = hs (c1G p t) P r + hs (c1L p t \ c1G p t) P r + hs C P r := fun P r => by
    have a := compl_hs (subset_univ (c1L p t')) P r
    rw [← compl_eq_univ_sdiff, al, compl_hs s2 P r] at a; omega
  have gg : Disjoint (c1G p t) (c1G p t') := disjoint_of_subset_left s1 (disjoint_of_subset_right s2 dL)
  have hh' : Disjoint (c1L p t \ c1G p t) (c1L p t' \ c1G p t') := disjoint_of_subset_left sdiff_subset (disjoint_of_subset_right sdiff_subset dL)
  have hC : Disjoint ((c1L p t \ c1G p t) ∪ (c1L p t' \ c1G p t')) C := by
    rw [disjoint_left]; intro i; simp only [C, mem_union, mem_sdiff, mem_compl]; tauto
  have go : Disjoint (c1G p t ∪ c1G p t') (((c1L p t \ c1G p t) ∪ (c1L p t' \ c1G p t')) ∪ C) := by
    have dl := disjoint_left.mp dL
    rw [disjoint_left]; intro i; have := @dl i; have := @s1 i; have := @s2 i
    simp only [C, mem_union, mem_sdiff, mem_compl]; tauto
  rw [← cC, ← cH, ← cH']
  have st := fun l r => state1 p t l r
  have st' := fun l r => state1 p t' l r
  have hdis : Disjoint (c1L p t \ c1G p t) C := disjoint_of_subset_left subset_union_left hC
  have hdis' : Disjoint (c1L p t' \ c1G p t') C := disjoint_of_subset_left subset_union_right hC
  rw [round_eq]
  refine (umean_mono fun l => ?_).trans_eq (umean_const L16 _)
  simp only [pr1_pair p hne]
  set G := c1G p t
  set G' := c1G p t'
  set H := c1L p t \ G
  set H' := c1L p t' \ G'
  have cqG : G.card ≤ q := by omega
  have cqG' : G'.card ≤ q := by omega
  have q1 := pr1_nonneg p t
  have q2 := pr1_nonneg p t'
  have kh0 : 0 ≤ kh := zero_le_one.trans hh.k1
  rw [← add_sum_erase _ _ (mem_univ l), sum15, ← add_assoc]
  unfold dV mg2
  rw [← g1, ← g2]
  refine add_le_add ?_ ?_
  · -- the leaves `l` and `l + 8`
    have W : ∀ (P Q : Finset L16), Disjoint P Q → ∀ (S : Finset I) (x y z B : ℚ), ((P.card * x + Q.card * y + (16 - P.card - Q.card) * z) / 16) = B →
        umean (I → L16) (fun r => ∏ i ∈ S, w3 P Q x y z (r i)) = B ^ S.card := fun P Q h S x y z B hB => by
      simp_rw [w3_prod h]; rw [mean_w3 h, hB]
    have two : ∀ m : L16, ({m, m + 8} : Finset L16) = {l, l + 8} → umean (I → L16) (fun r => pr1 p t l r * pr1 p t' m r * Φ (fun i => nx1 (p i) (r i)) (nx1 t l) (nx1 t' m)) ≤
        (gs.map fun g => (∑ x ∈ range (G.card + 1), ∑ z ∈ range (G'.card + 1), KF g (s1A p t) (s1B p t) x * KF g (s1A p t') (s1B p t') z * g.E x z) *
          ((14 * g.e0 + g.be + g.e1) / 16) ^ (H.card + H'.card) * ((14 * g.e0 + 2 * g.e1) / 16) ^ C.card).sum := fun m hm => by
      have sw : ∀ (S : Finset I) (r : I → L16), hs S {m} r + hs S {m + 8} r = hs S {l} r + hs S {l + 8} r := fun S r => by rw [← hs_pair, ← hs_pair, hm]
      refine le_trans (umean_mono fun r => ?_) (mean_list gs (F := fun g r => pr1 p t l r * pr1 p t' m r *
        (g.E (hs G {l} r) (hs G' {m} r) * g.be ^ (hs H {l} r + hs H' {m} r) * g.e1 ^ (hs G {l + 8} r + hs H {l + 8} r + (hs G' {m + 8} r + hs H' {m + 8} r) + hs C {l, l + 8} r) *
          g.e0 ^ (q - (hs univ {l} r + hs univ {l + 8} r)))) fun g hgm => ?_)
      · have := m1 (fun i => nx1 (p i) (r i)) (nx1 t l) (nx1 t' m) ((nx_last t t' l m).mpr (by rw [hm]; simp)) (fun e => ht ((nx_low t t' l m).mp e).1)
        obtain ⟨a1, a2, _, a4⟩ := st l r
        obtain ⟨b1, b2, _, _⟩ := st' m r
        have u1 := al {l} r
        have u2 := al {l + 8} r
        have w1 := sw G' r
        have w2 := sw H' r
        rw [card_G, card_G, a1, a2, b1, b2, a4, show hs univ {l} r + hs univ {l + 8} r - (hs G {l} r + hs H {l} r) - (hs G' {m} r + hs H' {m} r) =
          hs G {l + 8} r + hs H {l + 8} r + (hs G' {m + 8} r + hs H' {m + 8} r) + hs C {l, l + 8} r by rw [hs_pair]; omega] at this
        refine (mul_le_mul_of_nonneg_left this (mul_nonneg (q1 l r) (q2 m r))).trans_eq ?_
        unfold m1B; rw [← List.sum_map_mul_left]
      · have ok := hgs g hgm
        have be0 := ok.be0
        have e10 := ok.e10
        have e00 := ok.e00
        let wH : (I → L16) → ℚ := fun r => ∏ i ∈ H, w3 {l} {l + 8} g.be g.e1 g.e0 (r i)
        let wH' : (I → L16) → ℚ := fun r => ∏ i ∈ H', w3 {m} {m + 8} g.be g.e1 g.e0 (r i)
        let wC : (I → L16) → ℚ := fun r => ∏ i ∈ C, w3 {l, l + 8} ∅ g.e1 1 g.e0 (r i)
        have wp : ∀ r, 0 ≤ wH r * wH' r * wC r := fun r => by
          simp only [wH, wH', wC, w3_prod (d8 l), w3_prod (d8 m), w3_prod (disjoint_empty_right _)]; positivity
        have X := expG gg go l m (c := fun r => pr1 p t l r * (g.e1 ^ hs G {l + 8} r * g.e0 ^ (G.card - hs G {l} r - hs G {l + 8} r)))
          (c' := fun r => pr1 p t' m r * (g.e1 ^ hs G' {m + 8} r * g.e0 ^ (G'.card - hs G' {m} r - hs G' {m + 8} r))) (R := fun r => wH r * wH' r * wC r)
          (fun r r' e => by simp only [pr1_dep p t l r r' e, hs_dep G _ r r' e]) (fun r r' e => by simp only [pr1_dep p t' m r r' e, hs_dep G' _ r r' e])
          (fun r => by have := q2 m r; positivity) (fun r => by have := q1 l r; positivity) (((w_dep _ H).mul (w_dep _ H')).mul (w_dep _ C)) wp ok.E0 (by omega)
          (fun x hx => pr1_KW (hKF g hgm) p t l cqG hx) (fun x hx => pr1_KW (hKF g hgm) p t' m cqG' hx)
        rw [indep ((w_dep _ H).mul (w_dep _ H')) (w_dep _ C) hC, indep (w_dep _ H) (w_dep _ H') hh', W _ _ (d8 l) H g.be g.e1 g.e0 ((14 * g.e0 + g.be + g.e1) / 16) (by simp; ring),
          W _ _ (d8 m) H' g.be g.e1 g.e0 ((14 * g.e0 + g.be + g.e1) / 16) (by simp; ring),
          W _ _ (disjoint_empty_right _) C g.e1 1 g.e0 ((14 * g.e0 + 2 * g.e1) / 16) (by rw [card2 (p8 l).symm]; simp; ring), ← pow_add, ← mul_assoc] at X
        refine le_trans (le_of_eq (umean_congr fun r => ?_)) X
        simp only [wH, wH', wC, w3_prod (d8 l), w3_prod (d8 m), w3_prod (disjoint_empty_right _), hs_empty, pow_zero, mul_one, Nat.sub_zero]
        have u1 := al {l} r
        have u2 := al {l + 8} r
        have w1 := sw G' r
        have w2 := sw H' r
        have b1 := hs_le G {l, l + 8} r
        have b2 := hs_le G' {l, l + 8} r
        have b3 := hs_le H {l, l + 8} r
        have b4 := hs_le H' {l, l + 8} r
        have b5 := hs_le C {l, l + 8} r
        have b6 := hs_pair C l r
        rw [hs_pair] at b1 b2 b3 b4
        rw [show q - (hs univ {l} r + hs univ {l + 8} r) = (G.card - hs G {l} r - hs G {l + 8} r) + (G'.card - hs G' {m} r - hs G' {m + 8} r) +
          (H.card - hs H {l} r - hs H {l + 8} r) + (H'.card - hs H' {m} r - hs H' {m + 8} r) + (C.card - hs C {l, l + 8} r) by omega]
        simp only [pow_add]
        ring
    rw [two_mul]
    exact add_le_add (two l rfl) (two (l + 8) (by rw [p88, pair_comm]))
  · -- 14 leaves
    obtain ⟨p0, p1⟩ := hP (s1A p t) (s1B p t) H.card (by omega)
    obtain ⟨p0', p1'⟩ := hP (s1A p t') (s1B p t') H'.card (by omega)
    refine cs14 l (fun m hm => ?_) p0 p0' p1 p1'
    obtain ⟨h1, h2⟩ := mem14 hm
    obtain ⟨h1', h2'⟩ := mem14 ((sym14 l m).mp hm)
    have γ0 : 0 ≤ (12 + 2 * kh) / 16 := by positivity
    rw [← g1, ← g2]
    have X := prodG gg go l m (c := fun r => pr1 p t l r * (kh ^ (hs G {l + 8} r + hs G {m + 8} r) * kh ^ hs G {m} r))
      (c' := fun r => pr1 p t' m r * (kh ^ (hs G' {m + 8} r + hs G' {l + 8} r) * kh ^ hs G' {l} r))
      (R := fun x z r => kh ^ hs H {m, m + 8} r * Zt Y H C l x r * (kh ^ hs H' {l, l + 8} r * Zt Y H' C m z r))
      (fun r r' e => by simp only [pr1_dep p t l r r' e, hs_dep G _ r r' e]) (fun r r' e => by simp only [pr1_dep p t' m r r' e, hs_dep G' _ r r' e])
      (fun r => by have := q1 l r; positivity) (fun r => by have := q2 m r; positivity)
      (fun x z r r' e => by
        have e1 : ∀ i ∈ H, r i = r' i := fun i hi => e i (mem_union_left _ (mem_union_left _ hi))
        have e2 : ∀ i ∈ H', r i = r' i := fun i hi => e i (mem_union_left _ (mem_union_right _ hi))
        have e3 : ∀ i ∈ C, r i = r' i := fun i hi => e i (mem_union_right _ hi)
        simp only [Zt, hs_dep H _ r r' e1, hs_dep H' _ r r' e2, hs_dep C _ r r' e3])
      (A := fun x => b16 ((12 + 2 * kh) / 16) Y x H.card (q - s1A p t - s1B p t - H.card)) (A' := fun x => b16 ((12 + 2 * kh) / 16) Y x H'.card (q - s1A p t' - s1B p t' - H'.card))
      (fun x hx => b16_nn γ0 hY.nn (by omega)) (fun x hx => b16_nn γ0 hY.nn (by omega))
      (fun x hx z hz => by
        refine (neg5 hY hh' hC h1 h2 kh0 (by omega) (by omega)).trans ?_
        rw [mean_Zt Y hdis h1 h2, mean_Zt Y hdis' h1' h2']
        exact mul_le_mul (b16_mono γ0 hY (by omega) (by omega)) (b16_mono γ0 hY (by omega) (by omega)) (b16_nn γ0 hY.nn (by omega)) (b16_nn γ0 hY.nn (by omega)))
      (fun x hx => pr1_KP hKD p t hm cqG hx) (fun x hx => pr1_KP hKD p t' ((sym14 l m).mp hm) cqG' hx)
    rw [dx_comm m l] at X
    refine le_trans (umean_mono fun r => ?_) X
    have := d (fun i => nx1 (p i) (r i)) (nx1 t l) (nx1 t' m) (fun e => by
      have := (nx_last t' t m l).mp e.symm
      simp only [mem_insert, mem_singleton] at this; tauto)
    obtain ⟨a1, a2, a3, _⟩ := st l r
    obtain ⟨b1, b2, b3, _⟩ := st' m r
    simp only [a1, a2, a3, b1, b2, b3] at this
    -- one side: the other target's classes `G'`, `H'` cost `kh` at `l` and `l + 8`
    have side : ∀ (G H G' H' : Finset I), G.card + H.card + (G'.card + H'.card) + C.card ≤ q → ∀ (l : L16) (o : ℕ), o = hs G' {l} r + hs H' {l} r + hs C {l} r →
        hs univ {l + 8} r = hs G {l + 8} r + hs H {l + 8} r + (hs G' {l + 8} r + hs H' {l + 8} r) + hs C {l + 8} r →
        0 ≤ Y (hs G {l} r) (hs H {l} r) (o + hs univ {l + 8} r) ∧ Y (hs G {l} r) (hs H {l} r) (o + hs univ {l + 8} r) ≤
          kh ^ (hs G {l + 8} r + (hs G' {l} r + hs G' {l + 8} r) + hs H' {l, l + 8} r) * Zt Y H C l (hs G {l} r) r := fun G H G' H' c l o ho u2 => by
      have b1 := hs_le G {l, l + 8} r
      have b2 := hs_le G' {l, l + 8} r
      have b3 := hs_le H {l, l + 8} r
      have b4 := hs_le H' {l, l + 8} r
      have b5 := hs_le C {l, l + 8} r
      rw [hs_pair] at b1 b2 b3 b4 b5
      refine ⟨hY.nn _ _ _ (by omega), ?_⟩
      have := h_add hh (a := hs G {l} r) (b := hs H {l} r) (h := hs H {l + 8} r + hs C {l, l + 8} r) (hs G {l + 8} r + (hs G' {l} r + hs G' {l + 8} r) + hs H' {l, l + 8} r)
        (by rw [hs_pair, hs_pair]; omega)
      refine le_trans (le_of_eq ?_) this
      rw [hs_pair, hs_pair, u2, ho]; congr 1; omega
    obtain ⟨n1, v1⟩ := side G H G' H' (by omega) l _ (co {l} r) (al {l + 8} r)
    obtain ⟨n2, v2⟩ := side G' H' G H (by omega) m _ (co' {m} r) (by rw [al {m + 8} r]; omega)
    have := this.trans (mul_le_mul v1 v2 n2 (n1.trans v1))
    refine (mul_le_mul_of_nonneg_left this (mul_nonneg (q1 l r) (q2 m r))).trans_eq ?_
    simp only [pow_add]; ring
end P512S
