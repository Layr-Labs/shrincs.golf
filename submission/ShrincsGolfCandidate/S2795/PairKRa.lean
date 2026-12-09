import ShrincsGolfCandidate.S2795.PairKVa
import ShrincsGolfCandidate.S2795.PairKZa
import ShrincsGolfCandidate.S2795.PairKStA
/-! # The steps of round 1 are right: the 15 other leaves (`PairKRa.lean`) -/
namespace P512K
open P512S Finset PowerSeries P512P P512V
open P512G hiding cond_ble an_eq
open scoped Nat
set_option exponentiation.threshold 100000
theorem eq3_eq {a b : P512K.T3} (h : eq3 a b = true) : a = b := eqL_eq (eqL_eq (eqL_eq fun _ _ h => Nat.eq_of_beq_eq_true h)) a b h
theorem tri_swap (s : ℕ) (f : ℕ → ℕ → ℚ) : ∑ x ∈ range (s + 1), ∑ z ∈ range (s - x + 1), f x z = ∑ x ∈ range (s + 1), ∑ z ∈ range (s - x + 1), f z x :=
  sum_comm' fun x y => by simp only [mem_range]; omega
theorem b16_nn {γ : ℚ} (g0 : 0 ≤ γ) (T : P512K.T3) (e x H O : ℕ) : 0 ≤ b16 γ (tabQ T e) x H O :=
  tri_nn (by norm_num) (by norm_num) g0 fun _ _ _ => bin_nn (by norm_num) (by norm_num) fun _ _ => tq_nn _ _ _ _ _
/-- `bT_ok` for weights with another sum `N / M` than 1. -/
theorem bT_gen {w B A G M N q m e x H O : ℕ} {γ : ℚ} {T : P512K.T3} (hw : B = 2 ^ w) (hm : bd3 m T = true) (hq : q ≤ 28) (hM : N = A + A + G) (h16 : M = 16 * A) (A0 : 0 < A) (hγ : γ = G / M) (hB : m * 8 ^ 28 * N ^ 28 < B) (hx : x + O + H ≤ q) :
    b16 γ (tabQ T e) x H O ≤ (g3 (bT w A G M q T) x O H : ℚ) / 2 ^ e := by
  have M0 : 0 < M := by omega
  have N0 : 0 < N := by omega
  have p1 : ∀ {a b : ℕ}, a ≤ 28 → b ≤ 28 → m * 8 ^ a * N ^ b < B := fun ha hb => lt_of_le_of_lt (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) ha)) (Nat.pow_le_pow_right N0 hb)) hB
  have mB : m < B := by simpa using p1 (a := 0) (b := 0) (by omega) (by omega)
  obtain ⟨v, hv, hF⟩ := pk0_ok (e := e) hw hm mB hq (show x ≤ q by omega)
  obtain ⟨v1, h1, F1⟩ := stp_ok hw hv (show 8 = 0 + 1 + 7 by norm_num) (by norm_num) hF O (by simpa using p1 (a := O) (b := 0) (by omega) (by omega))
  obtain ⟨v2, h2, F2⟩ := stp_ok (R := q - x - O) (F := fun j k => bin O (1 / 8) (7 / 8) fun k' => tabQ T e x j (k + k')) (e := 8 ^ O * 2 ^ e) hw h1 hM N0 (fun j k h => by
    have := F1 j k (by omega)
    push_cast at this
    rw [zero_div, tri0] at this
    simpa using this) H (p1 (by omega) (by omega))
  have F2 := F2 0 0 (by omega)
  have s0 := pv_slot (show 0 < 29 * (q - x + 1) by omega) fun i _ => (h2.2 i).1.trans_lt (p1 (a := O) (b := H) (by omega) (by omega))
  rw [← h2.1, pow_zero, Nat.div_one] at s0
  have g : g3 (bT w A G M q T) x O H = cl ((stp w (29 * w) A A G)^[H] ((stp w (29 * w) 0 1 7)^[O] (pk0 w (mp (fun R => mp (fun r => pkn B 29 r) R) T) q x)) % B) (M ^ H * 8 ^ O) := by
    unfold g3 bT
    rw [fN_eq, fLL_eq, fN_eq]
    nrm
    rw [get_tab _ _ (by omega), fL_eq, get_tab _ _ (by omega), fL_eq, get_tab _ _ (by omega), its_get _ _ _ _ (by omega), its_get _ _ _ _ (by omega), md_eq, ← hw]
  rw [g, s0, le_div_iff₀ (by positivity)]
  refine cl_ge (by positivity) ?_
  have M1 : (M : ℚ) ≠ 0 := by positivity
  have N1 : (N : ℚ) ≠ 0 := by positivity
  have a : (A : ℚ) / M = 1 / 16 := by
    rw [h16]; have : (A : ℚ) ≠ 0 := by positivity
    push_cast; field_simp
  have b : ∀ X : ℚ, X / M = N / M * (X / N) := fun X => by field_simp
  simp only [zero_add, mul_zero] at F2
  unfold b16
  rw [hγ, ← a, b A, b G, tri_scale, div_pow]
  push_cast at F2 ⊢
  refine le_trans (le_of_eq ?_) F2
  field_simp
/-- Means as literals. -/
theorem stB_ok {w A G M N q e x H O : ℕ} {γ : ℚ} {T b : P512K.T3} (h : stB w A G M q T b = true) (hm : bd3 (2 ^ 64) T = true) (hq : q ≤ 28) (hM : N = A + A + G) (h16 : M = 16 * A) (A0 : 0 < A) (hγ : γ = G / M) (hB : 2 ^ 64 * 8 ^ 28 * N ^ 28 < 2 ^ w) (hx : x + O + H ≤ q) :
    b16 γ (tabQ T e) x H O ≤ (g3 b x O H : ℚ) / 2 ^ e ∧ g3 b x O H ≤ 2 ^ 74 := by
  obtain ⟨a, b'⟩ := cnd h
  have a := eq3_eq a
  exact ⟨a ▸ bT_gen rfl hm hq hM h16 A0 hγ hB hx, bd3_ok b' _ _ _⟩

/-! ### Two leaves in different pairs -/
/-- One entry of `dL`. -/
def dv (q : ℕ) (S : St) (c : Ck) (s H : ℕ) (t : ℕ × ℕ) : ℕ :=
  cl (g3 c.bW t.1 (q - s - H) H * g3 c.bW t.2 (q - s - H) H * 2 ^ eDq S) (2 ^ (2 * S.eW)) + cl (g3 c.bG t.1 (q - s - H) H * g3 c.bG t.2 (q - s - H) H * 2 ^ eDq S) (2 ^ (2 * S.eG)) +
    cl (g3 c.F1 t.1 t.2 H * get 0 (pwL q (fU S.f1) (2 ^ 19)) (s - t.1 - t.2) * get 0 (pwL q (fC S.f1) (2 ^ 23)) (q - s - H) * 2 ^ eDq S) (2 ^ (2 * S.g1 + 180)) +
    cl (g3 c.F2 t.1 t.2 H * get 0 (pwL q (fU S.f2) (2 ^ 19)) (s - t.1 - t.2) * get 0 (pwL q (fC S.f2) (2 ^ 23)) (q - s - H) * 2 ^ eDq S) (2 ^ (2 * S.g2 + 180))
/-- All conditions on the literals that feed `d`. -/
structure DOk (q : ℕ) (S : St) (L : Lc) (c : Ck) : Prop where
  W : bd3 (2 ^ 64) c.W = true
  G : bd3 (2 ^ 64) c.G = true
  bW : stB 272 1 14 16 q c.W c.bW = true
  bG : stB 272 1 14 16 q c.G c.bG = true
  F1 : stF q L.K1 S.f1 c.F1 = true
  F2 : stF q L.K1 S.f2 c.F2 = true
  S1 : stS q c.F1 = true
  S2 : stS q c.F2 = true
  d : ∀ s ≤ q, ∃ a n, a ≤ s ∧ s < a + n ∧ stD q S c a n = true
theorem dL_eq {q : ℕ} {S : St} {c : Ck} {s H : ℕ} : dL q S.eW S.eG (eDq S) c.bW c.bG c.F1 c.F2 (pwL q (fU S.f1) (2 ^. 19)) (pwL q (fC S.f1) (2 ^. 23)) (pwL q (fU S.f2) (2 ^. 19)) (pwL q (fC S.f2) (2 ^. 23)) (2 *. S.g1 +. 180) (2 *. S.g2 +. 180) s H = mp (dv q S c s H) (ix s) := by
  unfold dL
  rw [fL_eq, fL_eq, fN_eq, fN_eq, fN_eq, fN_eq, fN_eq, fN_eq, fN_eq, mp_eq, mp_eq]
  refine List.map_congr_left fun t ht => ?_
  have ht := ix_mem.mp ht
  have g : ∀ T : P512K.T3, ∀ x ≤ s, get 0 (bv q T s H) x = g3 T x (q - s - H) H := fun T x hx => get_tab _ _ (Nat.lt_succ_of_le hx)
  dsimp only
  rw [g _ _ (by omega), g _ _ (by omega), g _ _ (by omega), g _ _ (by omega)]; rfl
theorem stD_ok {q : ℕ} {S : St} {c : Ck} {a n s H : ℕ} (h : stD q S c a n = true) (ha : a ≤ s) (hs : s < a + n) (hH : s + H ≤ q) : get 0 (get [] c.d s) H = rk B7 (mp (dv q S c s H) (ix s)) 0 ∧ ∀ t ∈ ix s, dv q S c s H t ≤ 2 ^ 67 := by
  unfold stD at h
  rw [fL_eq, fL_eq, fL_eq, fL_eq, fN_eq, fN_eq, fN_eq, fN_eq, fN_eq] at h
  have h := al_ok h (s - a) (List.mem_range.mpr (by omega))
  rw [fN_eq, show a +. (s - a) = s by change a + (s - a) = s; omega] at h
  have h := al_ok h H (lt1 (show H ≤ q - s by omega))
  rw [fL_eq, dL_eq] at h
  obtain ⟨h1, h2⟩ := cnd h
  exact ⟨(Nat.eq_of_beq_eq_true h2).symm, fun t ht => bd_ok h1 _ (by rw [mp_eq]; exact List.mem_map_of_mem ht)⟩
theorem stS_ok {q : ℕ} {F : P512K.T3} (h : stS q F = true) {x z : ℕ} (hx : x + z ≤ q) (H : ℕ) : g3 F x z H = g3 F z x H := by
  have h := al_ok (al_ok h x (lt1 (by omega))) z (lt1 (show z ≤ q - x by omega))
  unfold g3; rw [eqL_eq (fun _ _ h => Nat.eq_of_beq_eq_true h) _ _ h]
theorem dv_sym {q : ℕ} {S : St} {L : Lc} {c : Ck} (h : DOk q S L c) {s H x z : ℕ} (hs : s ≤ q) (hx : x + z ≤ s) : dv q S c s H (x, z) = dv q S c s H (z, x) := by
  unfold dv; dsimp only
  rw [stS_ok h.S1 (show x + z ≤ q by omega), stS_ok h.S2 (show x + z ≤ q by omega), mul_comm (g3 c.bW x _ _), mul_comm (g3 c.bG x _ _), show s - x - z = s - z - x by omega]
theorem mrg_nn {K : ℕ → ℕ → ℕ → ℚ} (k0 : ∀ a b x, 0 ≤ K a b x) (f : PD0.FamL) (g a b a' b' : ℕ) : 0 ≤ mrg K (famQ f g) a b a' b' :=
  sum_nonneg fun x _ => sum_nonneg fun y _ => by have := k0 a b x; have := k0 a' b' y; unfold famQ; positivity
/-- One family: hits, means and the signatures outside. -/
theorem fam_ok {q g : ℕ} {f : PD0.FamL} {K1 F : P512K.T3} {K : ℕ → ℕ → ℕ → ℚ} (k0 : ∀ a b x, 0 ≤ K a b x) (hK : ∀ a b x, a + b ≤ 28 → x ≤ a + b → K a b x ≤ rd3 K1 a b x / 2 ^ 40) (hq : q ≤ 28) (h : stF q K1 f F = true) {eD s x z H : ℕ} (hx : x + z ≤ s) (hs : s + H ≤ q) :
    ((fU f : ℚ) / 2 ^ 19) ^ (s - x - z) * tri H (1 / 16) (1 / 16) ((12 * ((fU f : ℚ) / 2 ^ 19) + 2 * (famQ f g).v) / 16) (fun j k => mrg K (famQ f g) x j z k) * ((12 * ((fU f : ℚ) / 2 ^ 19) + 4 * (famQ f g).v) / 16) ^ (q - s - H) ≤
      (cl (g3 F x z H * get 0 (pwL q (fU f) (2 ^ 19)) (s - x - z) * get 0 (pwL q (fC f) (2 ^ 23)) (q - s - H) * 2 ^ eD) (2 ^ (2 * g + 180)) : ℚ) / 2 ^ eD := by
  unfold stF fam at h
  rw [fL_eq, fL3_eq, fL_eq, fL_eq] at h
  cases hc : (cond (bd3 (2 ^. 80) (kE q K1 (tab (Nat.succ q) fun k => cl (f.e0 ^. k *. 2 ^. 24) (2 ^. (16 *. k))))) (cond (bd (2 ^. 120) (eL q (fG f) (2 ^. 19))) (bd2 (2 ^. 116) f.E) false) false) with
  | false => exact absurd (((congrArg (fun b => cond b _ _) hc).symm.trans h)) (by simp)
  | true =>
    have h := (congrArg (fun b => cond b _ _) hc).symm.trans h
    obtain ⟨b1, b2⟩ := cnd hc
    obtain ⟨b2, b3⟩ := cnd b2
    change (fLL _ _ : Bool) = true at h
    rw [fLL_eq, fN_eq, fL3_eq, fL_eq, fL_eq] at h
    have t := fF2_ok (g := g) k0 hK hq rfl b1 b2 b3 (show x + z + H ≤ q by omega)
    rw [eq3_eq h] at t
    have u := pw_ge (q := q) (n := fU f) (d := 2 ^ 19) (v := (fU f : ℚ) / 2 ^ 19) (k := s - x - z) (by norm_num) (by push_cast; rfl) (by omega)
    have e : (12 * ((fU f : ℚ) / 2 ^ 19) + 4 * (famQ f g).v) / 16 = (fC f : ℕ) / (2 ^ 23 : ℕ) := by
      have e : fC f = 12 * fU f + 4 * (7 * f.e0 + f.be) := rfl
      rw [e]; unfold Fam.v famQ; push_cast; ring
    have v := pw_ge (q := q) (k := q - s - H) (by norm_num) e (by omega)
    have v0 : 0 ≤ (famQ f g).v := by unfold Fam.v famQ; positivity
    have m := mul3 u t v (by positivity) (tri_nn (by norm_num) (by norm_num) (by positivity) fun _ _ _ => mrg_nn k0 _ _ _ _ _ _) (by positivity)
    refine m.trans ?_
    rw [le_div_iff₀ (by positivity)]
    refine cl_ge (by positivity) (le_of_eq ?_)
    push_cast; rw [show 2 * g + 180 = 2 * g + 60 + 60 + 60 by ring, pow_add _ (2 * g + 60 + 60), pow_add _ (2 * g + 60)]; field_simp
theorem pr_ok {a b A B e eD : ℕ} {x y : ℚ} (hx : x ≤ (A : ℚ) / 2 ^ e) (hy : y ≤ (B : ℚ) / 2 ^ e) (x0 : 0 ≤ x) (y0 : 0 ≤ y) (ha : a = A) (hb : b = B) : x * y ≤ (cl (a * b * 2 ^ eD) (2 ^ (2 * e)) : ℚ) / 2 ^ eD := by
  subst ha hb
  refine (mul_le_mul hx hy y0 (x0.trans hx)).trans ?_
  rw [le_div_iff₀ (by positivity)]
  refine cl_ge (by positivity) (le_of_eq ?_)
  push_cast; rw [two_mul, pow_add]; field_simp
/-- The weights `u1`, `u2` of `Dt1`. -/
theorem u_eq (D : Dt1) (S : St) (h1 : D.u1 = (fU S.f1 : ℚ) / 2 ^ 19) (h2 : D.u2 = (fU S.f2 : ℚ) / 2 ^ 19) : D.u S (F1 S) = (fU S.f1 : ℚ) / 2 ^ 19 ∧ D.u S (F2 S) = (fU S.f2 : ℚ) / 2 ^ 19 := by
  unfold Dt1.u
  refine ⟨by rw [if_pos rfl, h1], ?_⟩
  rcases Classical.em (F2 S = F1 S) with h | h
  · rw [if_pos h]
    have e : ∀ {a b : ℕ}, (a : ℚ) / 2 ^ 16 = b / 2 ^ 16 → a = b := fun h => by exact_mod_cast (div_left_inj' (by positivity)).mp h
    have e1 := e (congrArg Fam.e1 h); have e0 := e (congrArg Fam.e0 h); have be := e (congrArg Fam.be h)
    rw [h1]; unfold fU; rw [e1, e0, be]
  · rw [if_neg h, h2]
theorem k1_nn (KT : List (List (List ℕ))) (a b x : ℕ) : 0 ≤ k1Q KT a b x := sum_nonneg fun _ _ => by unfold kdQ; positivity
/-- **Round 2 for two leaves in different pairs.** -/
theorem d1_ok {q : ℕ} {S : St} {L : Lc} {c : Ck} (hq : q ≤ 28) (hK : ∀ a b x, a + b ≤ 28 → x ≤ a + b → k1Q PD0.KT a b x ≤ rd3 L.K1 a b x / 2 ^ 40) (h : DOk q S L c) {D : Dt1} (h1 : D.u1 = (fU S.f1 : ℚ) / 2 ^ 19) (h2 : D.u2 = (fU S.f2 : ℚ) / 2 ^ 19) {s x z H : ℕ} (hx : x + z ≤ s) (hs : s + H ≤ q) :
    d1V (k1Q PD0.KT) (tabQ c.W S.eW) (tabQ c.G S.eG) [F1 S, F2 S] (D.u S) s x z H (q - s - H) ≤ (dv q S c s H (x, z) : ℚ) / 2 ^ eDq S := by
  obtain ⟨u1, u2⟩ := u_eq D S h1 h2
  have pB : 2 ^ 64 * 8 ^ 28 * 16 ^ 28 < 2 ^ 272 := by norm_num
  have B : ∀ {T b : P512K.T3} (e : ℕ), stB 272 1 14 16 q T b = true → bd3 (2 ^ 64) T = true → ∀ y ≤ s, b16 (14 / 16) (tabQ T e) y H (q - s - H) ≤ (g3 b y (q - s - H) H : ℚ) / 2 ^ e := fun e a b y hy =>
    (stB_ok a b hq (by norm_num) (by norm_num) (by norm_num) (by norm_num) pB (by omega)).1
  have n : ∀ (T : P512K.T3) (e y : ℕ), 0 ≤ b16 (14 / 16) (tabQ T e) y H (q - s - H) := fun T e y => b16_nn (by norm_num) _ _ _ _ _
  unfold d1V dv
  rw [List.map_cons, List.map_cons, List.map_nil, List.sum_cons, List.sum_cons, List.sum_nil, u1, u2, add_zero]
  have e : ∀ a b c d k : ℚ, (a + b + c + d) / k = a / k + b / k + c / k + d / k := by intros; ring
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_add, e, ← add_assoc]
  refine add_le_add (add_le_add (add_le_add ?_ ?_) ?_) ?_
  · exact pr_ok (B S.eW h.bW h.W x (by omega)) (B S.eW h.bW h.W z (by omega)) (n _ _ _) (n _ _ _) rfl rfl
  · exact pr_ok (B S.eG h.bG h.G x (by omega)) (B S.eG h.bG h.G z (by omega)) (n _ _ _) (n _ _ _) rfl rfl
  · exact fam_ok (k1_nn _) hK hq h.F1 hx hs
  · exact fam_ok (k1_nn _) hK hq h.F2 hx hs
/-- Sum over the far leaves, for a table `K` of two leaves. -/
theorem d14_ok {q m : ℕ} {S : St} {L : Lc} {c : Ck} {T : T2} {K : Tb4} (hq : q ≤ 28) (h : DOk q S L c) (hT : Rw2 m T K) (hm : m ≤ 14 * 2 ^ 64) {a b H : ℕ} (hs : a + b + H ≤ q) :
    ∑ x ∈ range (a + b + 1), ∑ z ∈ range (a + b - x + 1), K a b x z * ((dv q S c (a + b) H (x, z) : ℚ) / 2 ^ eDq S) ≤ (d14 T c.d (min a 8) (a + b - min a 8) H : ℚ) / 2 ^ (eDq S + 40) := by
  obtain ⟨i, n, hi, hn, hd⟩ := h.d (a + b) (by omega)
  obtain ⟨e, l⟩ := stD_ok hd hi hn (by omega)
  obtain ⟨f, r, hf⟩ := hT a b (by omega)
  have v : d14 T c.d (min a 8) (a + b - min a 8) H = ∑ x ∈ range (a + b + 1), ∑ z ∈ range (a + b - x + 1), f (x, z) * dv q S c (a + b) H (x, z) := by
    unfold d14
    rw [show min a 8 +. (a + b - min a 8) = a + b by change min a 8 + (a + b - min a 8) = a + b; omega, r, e]
    exact dt_ix (by omega) (fun t ht => (hf t.1 t.2 (ix_mem.mp ht)).1) l (by rw [B7e]; calc 435 * (m * 2 ^ 67) ≤ 435 * (14 * 2 ^ 64 * 2 ^ 67) := by gcongr
                                                                                  _ < 2 ^ 144 := by norm_num)
  rw [v, le_div_iff₀ (by positivity), sum_mul]; push_cast
  refine sum_le_sum fun x hx => ?_
  rw [sum_mul]
  refine sum_le_sum fun z hz => ?_
  have hx := mem_range.mp hx; have hz := mem_range.mp hz
  have := mul_le_mul_of_nonneg_right (hf x z (by omega)).2.2 (show (0 : ℚ) ≤ dv q S c (a + b) H (x, z) by positivity)
  refine le_trans (le_of_eq ?_) this
  rw [pow_add]; field_simp
/-! ### The leaf `l + 8` -/
theorem ckS_ok {q : ℕ} {E : T2} (h : ckS q E = true) {x z : ℕ} (hx : x + z ≤ q) : get 0 (get [] E x) z = get 0 (get [] E z) x :=
  Nat.eq_of_beq_eq_true (al_ok (al_ok h x (lt1 (by omega))) z (lt1 (show z ≤ q - x by omega)))
theorem t8_ok {q : ℕ} {T E : T2} {K : Tb4} (hq : q ≤ 28) (hT : Rw2 (2 ^ 64) T K) (hE : bd2 (2 ^ 112) E = true) {a b : ℕ} (hs : a + b ≤ q) :
    ∑ x ∈ range (a + b + 1), ∑ z ∈ range (a + b - x + 1), K a b x z * ((get 0 (get [] E x) z : ℕ) : ℚ) ≤ ((get 0 (get [] (t8 q T (e8 q E)) (min a 8)) (a + b - min a 8) : ℕ) : ℚ) * 2 ^ 8 := by
  obtain ⟨f, r, hf⟩ := hT a b (by omega)
  have c1 : ∀ n ≤ 2 ^ 112, cl n (2 ^ 48) ≤ 2 ^ 64 := fun n hn => by
    change (n + (2 ^ 48 - 1)) / 2 ^ 48 ≤ 2 ^ 64
    rw [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul (by norm_num)]; omega
  have v : get 0 (get [] (t8 q T (e8 q E)) (min a 8)) (a + b - min a 8) = ∑ x ∈ range (a + b + 1), ∑ z ∈ range (a + b - x + 1), f (x, z) * cl (get 0 (get [] E x) z) (2 ^ 48) := by
    unfold t8
    rw [get_tab _ _ (show min a 8 < Nat.succ (mn q 8) by rw [mn_eq]; omega)]
    nrm
    rw [get_tab _ _ (by omega), show min a 8 + (a + b - min a 8) = a + b by omega, r, e8, get_tab _ _ (show a + b < Nat.succ q by omega)]
    exact dt_ix (by omega) (fun t ht => (hf t.1 t.2 (ix_mem.mp ht)).1) (fun t _ => c1 _ (bd2_ok hE _ _)) (by rw [B7e]; norm_num)
  rw [v]; push_cast; rw [sum_mul]
  refine sum_le_sum fun x hx => ?_
  rw [sum_mul]
  refine sum_le_sum fun z hz => ?_
  have hx := mem_range.mp hx; have hz := mem_range.mp hz
  obtain ⟨-, k0, k1⟩ := hf x z (by omega)
  have c := cl_le (n := get 0 (get [] E x) z) (d := 2 ^ 48) (by norm_num)
  rw [div_le_iff₀ (by positivity)] at c
  have k1 : K a b x z ≤ f (x, z) / 2 ^ 40 := by rwa [le_div_iff₀ (by positivity)]
  refine (mul_le_mul k1 c (by positivity) (by positivity)).trans (le_of_eq ?_)
  push_cast; ring
theorem m8_ok {q h eD : ℕ} {n : PD0.FamL} {T : T2} {K : Tb4} (hq : q ≤ 28) (hT : Rw2 (2 ^ 64) T K) (hE : bd2 (2 ^ 112) n.E = true) (hh : 48 ≤ 2 * h) {a b H : ℕ} (hs : a + b + H ≤ q) :
    ∑ x ∈ range (a + b + 1), ∑ z ∈ range (a + b - x + 1), K a b x z * m81 (famQ n h) x z H (q - (a + b) - H) ≤
      (cl (get 0 (get [] (t8 q T (e8 q n.E)) (min a 8)) (a + b - min a 8) * get 0 (pwL q (14 * n.e0 + 2 * n.be) (2 ^ 20)) H * get 0 (pwL q (14 * n.e0 + 2 * n.e1) (2 ^ 20)) (q - (a + b) - H) * 2 ^ eD) (2 ^ (2 * h - 48 + 120)) : ℚ) / 2 ^ (eD + 40) := by
  have t := t8_ok hq hT hE (show a + b ≤ q by omega)
  have a1 := pw_ge (q := q) (n := 14 * n.e0 + 2 * n.be) (d := 2 ^ 20) (v := (14 * (famQ n h).e0 + 2 * (famQ n h).be) / 16) (k := H) (by norm_num) (by unfold famQ; push_cast; ring) (by omega)
  have a2 := pw_ge (q := q) (n := 14 * n.e0 + 2 * n.e1) (d := 2 ^ 20) (v := (14 * (famQ n h).e0 + 2 * (famQ n h).e1) / 16) (k := q - (a + b) - H) (by norm_num) (by unfold famQ; push_cast; ring) (by omega)
  have s0 : 0 ≤ ∑ x ∈ range (a + b + 1), ∑ z ∈ range (a + b - x + 1), K a b x z * ((get 0 (get [] n.E x) z : ℕ) : ℚ) := sum_nonneg fun x hx => sum_nonneg fun z hz => by
    have hx := mem_range.mp hx; have hz := mem_range.mp hz
    obtain ⟨f, r, hf⟩ := hT a b (by omega)
    exact mul_nonneg (hf x z (by omega)).2.1 (by positivity)
  have m := mul3 t a1 a2 s0 (by unfold famQ; positivity) (by unfold famQ; positivity)
  have e : ∑ x ∈ range (a + b + 1), ∑ z ∈ range (a + b - x + 1), K a b x z * m81 (famQ n h) x z H (q - (a + b) - H) =
      (∑ x ∈ range (a + b + 1), ∑ z ∈ range (a + b - x + 1), K a b x z * ((get 0 (get [] n.E x) z : ℕ) : ℚ)) * ((14 * (famQ n h).e0 + 2 * (famQ n h).be) / 16) ^ H * ((14 * (famQ n h).e0 + 2 * (famQ n h).e1) / 16) ^ (q - (a + b) - H) / 2 ^ (2 * h) := by
    rw [sum_mul, sum_mul, sum_div]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_mul, sum_mul, sum_div]
    refine sum_congr rfl fun z _ => ?_
    rw [show m81 (famQ n h) x z H (q - (a + b) - H) = ((get 0 (get [] n.E x) z : ℕ) : ℚ) / 2 ^ (2 * h) * ((14 * (famQ n h).e0 + 2 * (famQ n h).be) / 16) ^ H * ((14 * (famQ n h).e0 + 2 * (famQ n h).e1) / 16) ^ (q - (a + b) - H) from rfl]; ring
  rw [e]
  refine (div_le_div_of_nonneg_right m (by positivity)).trans ?_
  rw [le_div_iff₀ (by positivity)]
  refine cl_ge (by positivity) (le_of_eq ?_)
  obtain ⟨k, hk⟩ : ∃ k, 2 * h = k + 48 := ⟨2 * h - 48, by omega⟩
  rw [hk, Nat.add_sub_cancel, pow_add (2 : ℚ) eD, pow_add (2 : ℚ) k]; push_cast; rw [pow_add (2 : ℚ) k]; field_simp
theorem m81_sym {q : ℕ} {n : PD0.FamL} (hS : ckS q n.E = true) (h H O : ℕ) {x z : ℕ} (hx : x + z ≤ q) : m81 (famQ n h) x z H O = m81 (famQ n h) z x H O := by
  unfold m81
  rw [show (famQ n h).E x z = (famQ n h).E z x from congrArg (fun n : ℕ => (n : ℚ) / 2 ^ (2 * h)) (ckS_ok hS hx)]
end P512K
