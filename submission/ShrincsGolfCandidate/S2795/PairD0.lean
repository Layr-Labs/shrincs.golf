import ShrincsGolfCandidate.S2795.PairTwo
/-! The step D0: `d0_step` and `absorb`. -/
namespace P512S
open ShrincsGolfCandidate.M167_2832.OccFirewall (umean umean_const umean_mono umean_nonneg umean_congr umean_mul_left
  umean_mul_right umean_sum umean_prod umean_equiv umean_add)
open ShrincsGolfCandidate.M167_2832.OccDPBridge (umean_comm)
open Finset
variable {I : Type} [Fintype I] [DecidableEq I]

theorem state (p : I → Owner) (t : Owner) (l : Leaf) (r : I → Leaf) :
    sA (fun i => shift (p i) (r i)) (shift t l) = hc (clG p t) l r ∧
    sB (fun i => shift (p i) (r i)) (shift t l) = hc (clL p t \ clG p t) l r ∧
    sH (fun i => shift (p i) (r i)) (shift t l) = hc (clL p t)ᶜ l r ∧
    (clL (fun i => shift (p i) (r i)) (shift t l)).card = hc univ l r := by
  obtain ⟨h1, h2, h3⟩ := next_state p t l r
  have hx : (univ.filter fun i : clG p t => r i.val = l).card = hc (clG p t) l r := card_in (clG p t) fun i => r i = l
  have hj : ((clL p t).filter fun i => i ∉ clG p t ∧ r i = l).card = hc (clL p t \ clG p t) l r := by
    unfold hc; congr 1; ext i; simp only [mem_filter, mem_sdiff]; tauto
  have hk : (univ.filter fun i => i ∉ clL p t ∧ r i = l).card = hc (clL p t)ᶜ l r := by
    unfold hc; congr 1; ext i; simp only [mem_filter, mem_compl, mem_univ]; tauto
  rw [hx] at h1 h2 h3; rw [hj] at h2 h3; rw [hk] at h3
  have hu : hc univ l r = hc (clL p t) l r + hc (clL p t)ᶜ l r := by rw [← hc_union disjoint_compl_right, union_compl]
  have hl := hc_L p t l r
  unfold sA sB sH
  refine ⟨h1, ?_, ?_, ?_⟩ <;> omega

theorem leaves (l : Leaf) (g : ℕ → ℚ) : ∑ m ∈ univ.erase l, g (dvl l m) = 4 * g 0 + 2 * g 1 + g 2 := by
  have e : ∀ m, g (dvl l m) = ∑ d ∈ range 3, if dvl l m = d then g d else 0 := fun m => by
    rw [sum_ite_eq, if_pos]; unfold dvl; split_ifs <;> simp
  have c : ∀ l : Leaf, ((univ.erase l).filter fun m => dvl l m = 0).card = 4 ∧ ((univ.erase l).filter fun m => dvl l m = 1).card = 2 ∧
    ((univ.erase l).filter fun m => dvl l m = 2).card = 1 := by unfold dvl; decide
  obtain ⟨c0, c1, c2⟩ := c l
  rw [sum_congr rfl fun m _ => e m, sum_comm]
  simp only [← sum_filter, sum_const, sum_range_succ, range_zero, sum_empty, c0, c1, c2, nsmul_eq_mul]
  push_cast; ring

theorem cs3 {x y z x' y' z' n n' : ℚ} (h0 : 0 ≤ n) (h0' : 0 ≤ n') (h : 4 * x ^ 2 + 2 * y ^ 2 + z ^ 2 ≤ n ^ 2)
    (h' : 4 * x' ^ 2 + 2 * y' ^ 2 + z' ^ 2 ≤ n' ^ 2) : 4 * (x * x') + 2 * (y * y') + z * z' ≤ n * n' := by
  refine le_of_sq_le_sq ?_ (mul_nonneg h0 h0')
  have := mul_le_mul h h' (by positivity) (by positivity)
  nlinarith [sq_nonneg (x * y' - y * x'), sq_nonneg (x * z' - z * x'), sq_nonneg (y * z' - z * y')]

/-- **Step D0.** Two targets with different last leaves, one middle round. -/
theorem d0_step {q : ℕ} (hI : Fintype.card I = q) {K1 : ℕ → ℕ → ℕ → ℚ} {KD : ℕ → ℕ → ℕ → ℕ → ℕ → ℚ} (h1 : K1OK q K1) (hD : KDOK q KD)
    {κ κ' : ℚ} {W X NW NX : Tab} {fs : List Fam} (hf : ∀ f ∈ fs, f.Ok q) (tW : TabOk q κ W) (tX : TabOk q κ' X)
    (nW : NextOk KD q κ W NW) (nX : NextOk KD q κ' X NX) {Φ : (I → Owner) → Owner → Owner → ℚ}
    (d : D0OK q Φ (d0B K1 [W, X] [])) (m : M1OK q Φ (m1B fs)) :
    D0OK q (pairRound Φ) (d0B K1 [NW, NX] fs) := by
  intro p t t' ht
  have hne : t ≠ t' := fun h => ht (by rw [h])
  have cC : q - (clL p t).card - (clL p t').card = (clC p t t').card := by
    unfold clC; rw [card_compl, hI, card_union_of_disjoint (dL p ht), Nat.sub_sub]
  have lq : ∀ t, sA p t + sB p t + sH p t ≤ q := fun t => by rw [← card_L, ← hI]; exact card_le_univ _
  rw [cC]
  let V : Leaf → Leaf → ℚ := fun l m => umean (I → Leaf) fun r =>
    pr p t l r * pr p t' m r * Φ (fun i => shift (p i) (r i)) (shift t l) (shift t' m)
  have e : pairRound Φ p t t' = umean Leaf fun l => ∑ m, V l m := by
    unfold pairRound
    calc _ = umean (I → Leaf) fun r => umean Leaf fun l => ∑ m : Leaf,
          pr p t l r * pr p t' m r * Φ (fun i => shift (p i) (r i)) (shift t l) (shift t' m) := umean_congr fun r => by
          rw [umean_comm]
          refine umean_congr fun l => ?_
          rw [umean_sum]
          exact sum_congr rfl fun m _ => by rw [umean_mul_right, pr_pair p hne]
      _ = _ := by
          rw [umean_comm]; exact umean_congr fun l => umean_sum _ _
  rw [e]
  refine (umean_mono fun l => ?_).trans_eq (umean_const Leaf _)
  have pp : ∀ l m r, 0 ≤ pr p t l r * pr p t' m r := fun l m r => mul_nonneg (pr_nonneg _ _ _ _) (pr_nonneg _ _ _ _)
  -- same leaf
  have S : V l l ≤ (fs.map fun f => mrg K1 f (sA p t) (sB p t) (sA p t') (sB p t') * f.v ^ (sH p t + sH p t') *
      f.u ^ (clC p t t').card).sum := by
    have step : V l l ≤ umean (I → Leaf) fun r => (fs.map fun f => pr p t l r * pr p t' l r * (f.E (hc (clG p t) l r) (hc (clG p t') l r) *
        f.be ^ (hc (clL p t \ clG p t) l r + hc (clL p t' \ clG p t') l r) * f.e1 ^ hc (clC p t t') l r * f.e0 ^ (q - hc univ l r))).sum := by
      refine umean_mono fun r => ?_
      have := m (fun i => shift (p i) (r i)) (shift t l) (shift t' l) rfl (fun h => ht (congrArg Prod.fst h))
      obtain ⟨a1, a2, a3, a4⟩ := state p t l r
      obtain ⟨b1, b2, b3, b4⟩ := state p t' l r
      have g1 := card_G (fun i => shift (p i) (r i)) (shift t l)
      have g2 := card_G (fun i => shift (p i) (r i)) (shift t' l)
      have u : hc univ l r = hc (clL p t) l r + hc (clL p t') l r + hc (clC p t t') l r := by
        rw [← hc_union (dL p ht), ← hc_union (by unfold clC; exact disjoint_compl_right)]; unfold clC; rw [union_compl]
      have l1 := hc_L p t l r
      have l2 := hc_L p t' l r
      have hH : hc univ l r - (hc (clG p t) l r + hc (clL p t \ clG p t) l r) - (hc (clG p t') l r + hc (clL p t' \ clG p t') l r) =
        hc (clC p t t') l r := by omega
      rw [g1, g2, a1, a2, a4, b1, b2, hH] at this
      refine (mul_le_mul_of_nonneg_left this (pp l l r)).trans_eq ?_
      unfold m1B
      rw [← List.sum_map_mul_left]
    refine step.trans ?_
    clear step m
    induction fs with
    | nil => simp [umean_const]
    | cons f fs ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [umean_add]
      exact add_le_add (same hI h1 p ht l (hf f (by simp))) (ih fun f hm => hf f (by simp [hm]))
  -- different leaves
  have Dm : ∀ m ∈ univ.erase l, V l m ≤
      alK KD κ W q (dvl l m) (sA p t) (sB p t) (sH p t) * alK KD κ W q (dvl l m) (sA p t') (sB p t') (sH p t') +
      alK KD κ' X q (dvl l m) (sA p t) (sB p t) (sH p t) * alK KD κ' X q (dvl l m) (sA p t') (sB p t') (sH p t') := fun m hm => by
    have hlm : l ≠ m := (ne_of_mem_erase hm).symm
    refine le_trans ?_ (add_le_add (cross hI hD p ht hlm tW) (cross hI hD p ht hlm tX))
    rw [← umean_add]
    refine umean_mono fun r => ?_
    have := d (fun i => shift (p i) (r i)) (shift t l) (shift t' m) hlm
    obtain ⟨a1, a2, a3, _⟩ := state p t l r
    obtain ⟨b1, b2, b3, _⟩ := state p t' m r
    rw [a1, a2, a3, b1, b2, b3] at this
    simp only [d0B, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at this
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left this (pp l m r)
  rw [← add_sum_erase _ _ (mem_univ l)]
  have D' := sum_le_sum Dm
  rw [leaves l fun d => alK KD κ W q d (sA p t) (sB p t) (sH p t) * alK KD κ W q d (sA p t') (sB p t') (sH p t') +
      alK KD κ' X q d (sA p t) (sB p t) (sH p t) * alK KD κ' X q d (sA p t') (sB p t') (sH p t')] at D'
  obtain ⟨w0, w⟩ := nW _ _ _ (lq t)
  obtain ⟨w0', w'⟩ := nW _ _ _ (lq t')
  obtain ⟨x0, x⟩ := nX _ _ _ (lq t)
  obtain ⟨x0', x'⟩ := nX _ _ _ (lq t')
  have c1 := cs3 w0 w0' w w'
  have c2 := cs3 x0 x0' x x'
  simp only [d0B, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  linarith

theorem cs_aux {α : Type*} (fs : List α) (s s' : α → ℚ) (x y : ℚ) :
    (x * y + (fs.map fun f => s f * s' f).sum) ^ 2 ≤ (x ^ 2 + (fs.map fun f => s f ^ 2).sum) * (y ^ 2 + (fs.map fun f => s' f ^ 2).sum) := by
  induction fs generalizing x y with
  | nil => simp; nlinarith
  | cons f fs ih =>
    simp only [List.map_cons, List.sum_cons]
    have i := ih (s f) (s' f)
    have nA : 0 ≤ s f ^ 2 + (fs.map fun f => s f ^ 2).sum :=
      add_nonneg (sq_nonneg _) (List.sum_nonneg (by simp only [List.mem_map]; rintro _ ⟨a, _, rfl⟩; positivity))
    have nB : 0 ≤ s' f ^ 2 + (fs.map fun f => s' f ^ 2).sum :=
      add_nonneg (sq_nonneg _) (List.sum_nonneg (by simp only [List.mem_map]; rintro _ ⟨a, _, rfl⟩; positivity))
    generalize s f * s' f + (fs.map fun f => s f * s' f).sum = P at *
    generalize s f ^ 2 + (fs.map fun f => s f ^ 2).sum = A at *
    generalize s' f ^ 2 + (fs.map fun f => s' f ^ 2).sum = B at *
    have : 2 * (x * y * P) ≤ x ^ 2 * B + y ^ 2 * A := by
      refine le_of_sq_le_sq ?_ (by positivity)
      nlinarith [mul_le_mul_of_nonneg_left i (sq_nonneg (x * y)), sq_nonneg (x ^ 2 * B - y ^ 2 * A)]
    nlinarith

theorem cs_list {α : Type*} (fs : List α) (s s' : α → ℚ) {x y g g' : ℚ} (h0 : 0 ≤ g) (h0' : 0 ≤ g')
    (h : x ^ 2 + (fs.map fun f => s f ^ 2).sum ≤ g ^ 2) (h' : y ^ 2 + (fs.map fun f => s' f ^ 2).sum ≤ g' ^ 2) :
    x * y + (fs.map fun f => s f * s' f).sum ≤ g * g' := by
  refine le_of_sq_le_sq ((cs_aux fs s s' x y).trans ?_) (mul_nonneg h0 h0')
  rw [mul_pow]
  refine mul_le_mul h h' (add_nonneg (sq_nonneg _) (List.sum_nonneg ?_)) (sq_nonneg _)
  simp only [List.mem_map]; rintro _ ⟨a, _, rfl⟩; positivity

/-- **Absorbing the merge terms** into the second table. -/
theorem absorb {q : ℕ} {K1 : ℕ → ℕ → ℕ → ℚ} {W X G : Tab} {fs : List Fam} (hf : ∀ f ∈ fs, f.Ok q) (k0 : ∀ a b x, 0 ≤ K1 a b x)
    (X0 : ∀ a b h, a + b + h ≤ q → 0 ≤ X a b h) (G0 : ∀ a b h, a + b + h ≤ q → 0 ≤ G a b h)
    (S : Fam → Tab) (hS : ∀ f ∈ fs, ∀ a b h, a + b + h ≤ q → 0 ≤ S f a b h)
    (g : Fam → ℕ → ℚ) (hg0 : ∀ f ∈ fs, ∀ x, 0 ≤ g f x) (hg : ∀ f ∈ fs, ∀ x y, x + y ≤ q → f.E x y ≤ g f x * g f y)
    (w : Fam → ℕ → ℚ) (hw0 : ∀ f ∈ fs, ∀ n, 0 ≤ w f n) (hw : ∀ f ∈ fs, ∀ n ≤ q, f.u ^ q ≤ (w f n * f.u ^ n) ^ 2)
    (hSg : ∀ f ∈ fs, ∀ a b h, a + b + h ≤ q →
      (∑ x ∈ range (a + b + 1), K1 a b x * f.e0 ^ (a + b - x) * g f x) * f.v ^ h * w f (a + b + h) ≤ S f a b h)
    (hG : ∀ a b h, a + b + h ≤ q → X a b h ^ 2 + (fs.map fun f => S f a b h ^ 2).sum ≤ G a b h ^ 2)
    {a b h a' b' h' C : ℕ} (hC : a + b + h + (a' + b' + h') + C = q) :
    d0B K1 [W, X] fs a b h a' b' h' C ≤ d0B K1 [W, G] [] a b h a' b' h' C := by
  have n1 : a + b + h ≤ q := by omega
  have n2 : a' + b' + h' ≤ q := by omega
  have each : ∀ f ∈ fs, mrg K1 f a b a' b' * f.v ^ (h + h') * f.u ^ C ≤ S f a b h * S f a' b' h' := fun f hm => by
    have ok := hf f hm
    have e0 := ok.e00
    have up : 0 < f.u := by unfold Fam.u; have := ok.e10; linarith
    have vp : 0 ≤ f.v := by unfold Fam.v; have := ok.be0; linarith
    set z : ℕ → ℕ → ℚ := fun a b => ∑ x ∈ range (a + b + 1), K1 a b x * f.e0 ^ (a + b - x) * g f x with hz
    have z0 : ∀ a b, 0 ≤ z a b := fun a b => sum_nonneg fun x _ => by have := k0 a b x; have := hg0 f hm x; positivity
    have M : mrg K1 f a b a' b' ≤ z a b * z a' b' := by
      rw [hz]; simp only
      rw [sum_mul_sum]; unfold mrg
      refine sum_le_sum fun x hx => sum_le_sum fun y hy => ?_
      rw [mem_range] at hx hy
      have := hg f hm x y (by omega)
      have k1 := k0 a b x; have k2 := k0 a' b' y
      calc _ = K1 a b x * K1 a' b' y * f.e0 ^ (a + b - x + (a' + b' - y)) * f.E x y := by ring
        _ ≤ K1 a b x * K1 a' b' y * f.e0 ^ (a + b - x + (a' + b' - y)) * (g f x * g f y) :=
          mul_le_mul_of_nonneg_left this (by positivity)
        _ = _ := by rw [pow_add]; ring
    have w1 := hw0 f hm (a + b + h); have w2 := hw0 f hm (a' + b' + h')
    have U : f.u ^ C ≤ w f (a + b + h) * w f (a' + b' + h') := by
      have s1 := hw f hm _ n1
      have s2 := hw f hm _ n2
      have s3 := mul_le_mul s1 s2 (by positivity) (by positivity)
      have s4 : f.u ^ q ≤ w f (a + b + h) * f.u ^ (a + b + h) * (w f (a' + b' + h') * f.u ^ (a' + b' + h')) :=
        le_of_sq_le_sq (by rw [mul_pow, sq (f.u ^ q)]; exact s3) (by positivity)
      rw [← hC, pow_add, pow_add] at s4
      have pp : 0 < f.u ^ (a + b + h) * f.u ^ (a' + b' + h') := by positivity
      refine le_of_mul_le_mul_left ?_ pp
      calc _ ≤ _ := s4
        _ = _ := by ring
    have t1 := hSg f hm a b h n1
    have t2 := hSg f hm a' b' h' n2
    have z1 := z0 a b; have z2 := z0 a' b'
    calc _ ≤ z a b * z a' b' * f.v ^ (h + h') * (w f (a + b + h) * w f (a' + b' + h')) :=
          mul_le_mul (mul_le_mul_of_nonneg_right M (by positivity)) U (by positivity) (by positivity)
      _ = z a b * f.v ^ h * w f (a + b + h) * (z a' b' * f.v ^ h' * w f (a' + b' + h')) := by rw [pow_add]; ring
      _ ≤ _ := mul_le_mul t1 t2 (by positivity) (hS f hm _ _ _ n1)
  have c := cs_list fs (fun f => S f a b h) (fun f => S f a' b' h') (G0 _ _ _ n1) (G0 _ _ _ n2) (hG _ _ _ n1) (hG _ _ _ n2)
  have l := List.sum_le_sum each
  simp only [d0B, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  linarith
end P512S
