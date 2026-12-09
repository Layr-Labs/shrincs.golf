import ShrincsGolfCandidate.S2795.PairKZc
/-! # Round 0 of the pair table, kernel program: product tables (`PairKZd.lean`) -/
namespace P512Z
open P512S hiding cm
open Finset PowerSeries P512P P512K
open P512G hiding cond_ble an_eq g2
open scoped Nat
set_option exponentiation.threshold 100000
/-- Coefficient `q` with two more classes. -/
theorem gc (q : ℕ) (p : PS) (α β : ℚ) (F : ℕ → ℕ → ℚ) : coeff q (p * g2 α β F) = ∑ r ∈ range (q + 1), ∑ c ∈ range (q - r + 1), α ^ r * β ^ c / (r ! * c !) * (F r c * coeff (q - r - c) p) := by
  have e : ∀ s ∈ range (q + 1), coeff s (g2 α β F) * coeff (q - s) p = ∑ r ∈ range (s + 1), α ^ r * β ^ (s - r) / (r ! * (s - r)!) * (F r (s - r) * coeff (q - (r + (s - r))) p) := fun s _ => by
    rw [g2, coeff_mk, sum_mul]
    exact sum_congr rfl fun r hr => by rw [Nat.add_sub_cancel' (Nat.lt_succ_iff.mp (mem_range.mp hr))]; ring
  rw [mul_comm, cm, sum_congr rfl e, sum_range_diag_flip (q + 1) fun r c => α ^ r * β ^ c / (r ! * c !) * (F r c * coeff (q - (r + c)) p)]
  refine sum_congr rfl fun r hr => ?_
  rw [Nat.succ_sub (Nat.lt_succ_iff.mp (mem_range.mp hr))]
  exact sum_congr rfl fun c _ => by rw [Nat.sub_sub]
theorem prV_ps {go : ℕ} (g0 : 0 < go) (P P' : ℕ → ℕ → ℚ) (M b h cc : ℚ) (R : ℕ) : prV P P' (32 * go) M b h cc R = (1 / (go * 2 : ℕ)) ^ R * (R ! * coeff R (g2 (M / 16) (cc / 16) fun r c => avP P M b h r c * avP P' M b h r c)) := by
  have g1 : (go : ℚ) ≠ 0 := by positivity
  unfold prV
  rw [g2, coeff_mk, ← sum_range_reflect, mul_sum, mul_sum]
  refine sum_congr rfl fun r hr => ?_
  have hr := mem_range.mp hr
  rw [show R + 1 - 1 - r = R - r by omega, show R - (R - r) = r by omega, P512K.ch (by omega), show R - (R - r) = r by omega]
  have e : (1 / ((go * 2 : ℕ) : ℚ)) ^ R = (1 / (go * 2 : ℕ)) ^ (R - r) * (1 / (go * 2 : ℕ)) ^ r := by rw [← pow_add]; congr 1; omega
  have a : cc / (32 * go) = 1 / (go * 2 : ℕ) * (cc / 16) := by push_cast; field_simp; ring
  have b : M / (32 * go) = 1 / (go * 2 : ℕ) * (M / 16) := by push_cast; field_simp; ring
  rw [a, b, e, mul_pow, mul_pow]
  have := f0 r; have := f0 (R - r); field_simp
/-- Cells that the product tables average over. -/
def cM (c : CeN) : ℕ := 2 * c.b + 2 * c.h + c.o
def av (P : Tab) (c : CeN) (x r k : ℕ) : ℚ := avP (P x) (cM c : ℕ) (c.b : ℕ) (c.h : ℕ) r k
def pV' (P : Tab) (go : ℕ) (c : CeN) (x z R : ℕ) : ℚ := prV (P x) (P z) (32 * go) (cM c : ℕ) (c.b : ℕ) (c.h : ℕ) (c.cc : ℕ) R
theorem av_nn {P : Tab} (hP : ∀ a b h, 0 ≤ P a b h) (c : CeN) (x r k : ℕ) : 0 ≤ av P c x r k := by
  have h : (0 : ℚ) ≤ ((cM c : ℕ) : ℚ) - (c.b : ℕ) - (c.h : ℕ) := by unfold cM; push_cast; have := Nat.cast_nonneg (α := ℚ) c.b; have := Nat.cast_nonneg (α := ℚ) c.h; have := Nat.cast_nonneg (α := ℚ) c.o; linarith
  unfold av avP tri bin
  exact sum_nonneg fun j _ => mul_nonneg (by positivity) (mul_nonneg (by positivity) (sum_nonneg fun i _ => mul_nonneg (by positivity) (mul_nonneg (mul_nonneg (by positivity) (pow_nonneg (div_nonneg h (by positivity)) _)) (hP _ _ _))))
/-- What the programs need from `w` and `V` of one kind of cells. -/
structure WV (q K e : ℕ) (P : Tab) (c : CeN) (w : P512K.T2) (V : P512K.T3) : Prop where
  c0 : K = 28 ∨ c.cc = 0
  wk : ∀ r k, r + k ≤ q → ((cM c : ℕ) / 16 : ℚ) ^ r * ((c.cc : ℕ) / 16 : ℚ) ^ k / (r ! * k !) * 2 ^ 56 ≤ (get 0 (get [] w r) k : ℕ)
  vk : ∀ x r k, x + r + k ≤ q → k ≤ K → av P c x r k * 2 ^ e ≤ (g3 V x r k : ℕ)
  b : ∀ x r k, g3 V x r k ≤ 2 ^ 72
  n : ∀ a b h, 0 ≤ P a b h
theorem rcS_le {q K e : ℕ} {P : Tab} {c : CeN} {w : P512K.T2} {V : P512K.T3} (hq : q ≤ 28) (h : WV q K e P c w V) {u : ℕ → ℕ → ℚ} {f : ℕ → ℕ → ℕ → ℕ} {t : ℚ} (hf : ∀ r k, r + k ≤ q → k ≤ K → u r k * t ≤ (f r k (q - r - k) : ℕ)) :
    (∑ r ∈ range (q + 1), ∑ k ∈ range (q - r + 1), ((cM c : ℕ) / 16 : ℚ) ^ r * ((c.cc : ℕ) / 16 : ℚ) ^ k / (r ! * k !) * u r k) * (2 ^ 56 * t) ≤ rcS q K w f := by
  have e1 : rcS q K w f = ∑ r ∈ range (q + 1), ∑ k ∈ range (min K (q - r) + 1), get 0 (get [] w r) k * f r k (q - r - k) := by
    unfold rcS
    rw [P512G.an_eq, zero_add, sumR]
    exact sum_congr rfl fun r _ => by rw [P512G.an_eq, zero_add, sumR, mn_eq]; rfl
  rw [e1, sum_mul]; push_cast
  refine sum_le_sum fun r hr => ?_
  have hr := mem_range.mp hr
  have e2 : (∑ k ∈ range (q - r + 1), ((cM c : ℕ) / 16 : ℚ) ^ r * ((c.cc : ℕ) / 16 : ℚ) ^ k / (r ! * k !) * u r k) = ∑ k ∈ range (min K (q - r) + 1), ((cM c : ℕ) / 16 : ℚ) ^ r * ((c.cc : ℕ) / 16 : ℚ) ^ k / (r ! * k !) * u r k := by
    rcases h.c0 with hC | hC
    · rw [show min K (q - r) = q - r by omega]
    · refine (sum_subset (range_mono (by omega)) fun k hk hk' => ?_).symm
      have hk' : k ≠ 0 := fun h => hk' (by rw [h]; simp)
      rw [hC, Nat.cast_zero, zero_div, zero_pow hk']; ring
  rw [e2, sum_mul]
  refine sum_le_sum fun k hk => ?_
  have hk := mem_range.mp hk
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_left (hf r k (by omega) (by omega)) (by positivity)).trans (mul_le_mul_of_nonneg_right (h.wk r k (by omega)) (Nat.cast_nonneg _)))
  ring
theorem gcs {q : ℕ} (s : Finset ℕ) (t : ℕ → Finset ℕ) (a : ℕ → ℕ → PS) (α β : ℚ) (F : ℕ → ℕ → ℕ → ℕ → ℚ) : coeff q (∑ x ∈ s, ∑ z ∈ t x, a x z * g2 α β (F x z)) =
    ∑ r ∈ range (q + 1), ∑ k ∈ range (q - r + 1), α ^ r * β ^ k / (r ! * k !) * ∑ x ∈ s, ∑ z ∈ t x, F x z r k * coeff (q - r - k) (a x z) := by
  simp only [map_sum, gc]
  have e : ∀ x ∈ s, (∑ z ∈ t x, ∑ r ∈ range (q + 1), ∑ k ∈ range (q - r + 1), α ^ r * β ^ k / (r ! * k !) * (F x z r k * coeff (q - r - k) (a x z))) = ∑ r ∈ range (q + 1), ∑ k ∈ range (q - r + 1), α ^ r * β ^ k / (r ! * k !) * ∑ z ∈ t x, F x z r k * coeff (q - r - k) (a x z) := fun x _ => by
    rw [sum_comm]; refine sum_congr rfl fun r _ => ?_
    rw [sum_comm]; exact sum_congr rfl fun k _ => (mul_sum _ _ _).symm
  rw [sum_congr rfl e, sum_comm]; refine sum_congr rfl fun r _ => ?_
  rw [sum_comm]; exact sum_congr rfl fun k _ => (mul_sum _ _ _).symm
theorem slm {B X n k : ℕ} (h : k < n) : X % B ^ n / B ^ k % B = X / B ^ k % B := by
  obtain ⟨d, rfl⟩ : ∃ d, n = k + (d + 1) := ⟨n - k - 1, by omega⟩
  rw [pow_add, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ (dvd_pow_self B (by omega))]
section
variable {q go K e : ℕ} {P : Tab} {c : CeN} {w : P512K.T2} {V : P512K.T3} (hq : q ≤ 28) (g0 : 0 < go) (h : WV q K e P c w V)
include hq g0 h
/-- Two groups. -/
theorem pP_ok {A : List ℕ} {L : ℕ → ℕ → ℚ} (hA : Ser A L) : bin2 q (pB q (go * 2) L (pV' P go c)) * 2 ^ (168 + 2 * e) ≤ Un q go * pP q K w V A := by
  have e0 : bin2 q (pB q (go * 2) L (pV' P go c)) = _ := pB_ps fun x z R _ => prV_ps g0 (P x) (P z) _ _ _ _ R
  rw [e0, ← mul_assoc, mul_assoc _ _ (2 ^ _ : ℚ)]
  refine mul_le_mul_of_nonneg_left ?_ (Un_pos q g0).le
  simp only [← mul_assoc (aS L _) (aS L _)]
  rw [gcs, show (2 : ℚ) ^ (168 + 2 * e) = 2 ^ 56 * 2 ^ (112 + 2 * e) by rw [← pow_add]; congr 1; ring]
  refine rcS_le hq h fun r k hr hk => ?_
  rw [fN_eq]
  have p1 : PP B9 28 (29 * (2 ^ 72 * 2 ^ 80)) (2 ^ e * 2 ^ 56) (an (fun x => g3 V x r k *. get 0 A x) (List.range (Nat.succ (q - r - k))) 0) (∑ x ∈ range (q - r - k + 1), C (av P c x r k) * aS L x) :=
    psum (fun x hx => ((hA x (by omega)).smul (av_nn h.n c x r k) (by positivity) (h.vk x r k (by omega) hk)).mono (Nat.mul_le_mul_right _ (h.b x r k))) (by omega) le_rfl
  have p2 := (p1.mul p1 (by positivity) (by rw [B9e]; norm_num)).read (by rw [B9e]; norm_num) (show q - r - k ≤ 28 by omega)
  rw [slm (by omega)] at p2
  rw [sl_eq]
  refine le_trans (le_of_eq ?_) p2
  rw [show (2 : ℚ) ^ (112 + 2 * e) = 2 ^ e * 2 ^ 56 * (2 ^ e * 2 ^ 56) by rw [two_mul, pow_add, pow_add]; ring]
  congr 1
  rw [sum_mul_sum, map_sum]
  have z0 : ∀ x z, q - r - k < x + z → coeff (q - r - k) (aS L x * aS L z) = 0 := fun x z hx => aa_low L x z _ hx
  refine (sum_subset (range_mono (by omega)) fun x _ hx => sum_eq_zero fun z _ => ?_).symm.trans (sum_congr rfl fun x hx => ?_)
  · rw [z0 x z (by simp at hx; omega), mul_zero]
  · rw [map_sum]
    refine (sum_subset (range_mono (by omega)) fun z _ hz => ?_).symm.trans (sum_congr rfl fun z hz => ?_)
    · rw [z0 x z (by simp at hz; omega), mul_zero]
    · rw [show C (av P c x r k) * aS L x * (C (av P c z r k) * aS L z) = C (av P c x r k) * (C (av P c z r k) * (aS L x * aS L z)) by ring, C_cm, C_cm, ← mul_assoc]; rfl
/-- One group. -/
theorem pS_ok {T : P512K.T2} {ι : Type} {S : Finset ι} {F : ι → Tb3} (hT : Mat T fun N x z => ∑ i ∈ S, F i N x z) : (∑ i ∈ S, bin1 q (tB q (go * 2) (F i) (pV' P go c))) * 2 ^ (96 + 2 * e) ≤ Un q go * pS q K w V T := by
  rw [tB_sum]
  have e0 : bin1 q (tB q (go * 2) (fun N x z => ∑ i ∈ S, F i N x z) (pV' P go c)) = _ := tB_ps fun x z R _ => prV_ps g0 (P x) (P z) _ _ _ _ R
  generalize (fun N x z => ∑ i ∈ S, F i N x z) = F at hT e0 ⊢
  rw [e0, ← mul_assoc, mul_assoc _ _ (2 ^ _ : ℚ)]
  refine mul_le_mul_of_nonneg_left ?_ (Un_pos q g0).le
  rw [gcs, show (2 : ℚ) ^ (96 + 2 * e) = 2 ^ 56 * 2 ^ (40 + 2 * e) by rw [← pow_add]; congr 1; ring]
  refine rcS_le hq h fun r k hr hk => ?_
  rw [fL_eq, fN_eq]
  obtain ⟨N, hN⟩ : ∃ N, N = q - r - k := ⟨_, rfl⟩
  rw [← hN]
  refine cl_ge (by rw [fct_eq]; positivity) ?_
  rw [fct_eq, P512G.an_eq, zero_add, sumR, Nat.cast_sum]
  have c1 : (∑ x ∈ range (q + 1), ∑ z ∈ range (q - x + 1), av P c x r k * av P c z r k * coeff N (tS F x z)) * N ! = ∑ x ∈ range (N + 1), ∑ z ∈ range (N - x + 1), av P c x r k * av P c z r k * F N x z := by
    rw [sum_mul]
    refine (sum_subset (range_mono (by omega)) fun x _ hx => ?_).symm.trans (sum_congr rfl fun x hx => ?_)
    · rw [sum_eq_zero fun z _ => ?_, zero_mul]
      rw [tS_low F x z N (by simp at hx; omega), mul_zero]
    · have hx := mem_range.mp hx
      rw [sum_mul]
      refine (sum_subset (range_mono (by omega)) fun z _ hz => ?_).symm.trans (sum_congr rfl fun z hz => ?_)
      · rw [tS_low F x z N (by simp at hz; omega), mul_zero, zero_mul]
      · rw [tS, coeff_mk, if_pos (by have := mem_range.mp hz; omega)]; have := f0 N; field_simp
  change (∑ x ∈ range (q + 1), ∑ z ∈ range (q - x + 1), av P c x r k * av P c z r k * coeff N (tS F x z)) * 2 ^ (40 + 2 * e) * N ! ≤ _
  rw [mul_right_comm, c1, sum_mul]
  refine sum_le_sum fun x hx => ?_
  have hx := mem_range.mp hx
  obtain ⟨f, f1, f2⟩ := hT N x (by omega) (by omega)
  have hB : (N + 1) * (2 ^ 66 * 2 ^ 72) < B7 := lt_of_le_of_lt (Nat.mul_le_mul_right _ (show N + 1 ≤ 29 by omega)) (by rw [B7e]; norm_num)
  nrm
  rw [get_tab _ _ hx, f1, dt_tab B7e (m := 2 ^ 66) (m' := 2 ^ 72) (fun z hz => (f2 z hz).1) (fun z _ => h.b z r k) hB]
  rw [Nat.cast_mul, Nat.cast_sum, mul_sum, sum_mul]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (range_mono (show N - x + 1 ≤ N + 1 by omega)) fun z _ _ => by positivity)
  refine sum_le_sum fun z hz => ?_
  have hz := mem_range.mp hz
  have a := (f2 z (by omega)).2 (by omega)
  have b := h.vk x r k (by omega) hk
  have d := h.vk z r k (by omega) hk
  have nx := av_nn h.n c x r k
  have nz := av_nn h.n c z r k
  rw [Nat.cast_mul]
  calc av P c x r k * av P c z r k * F N x z * 2 ^ (40 + 2 * e) = av P c x r k * 2 ^ e * ((F N x z * 2 ^ 40) * (av P c z r k * 2 ^ e)) := by rw [two_mul, pow_add, pow_add]; ring
    _ ≤ av P c x r k * 2 ^ e * (f z * (g3 V z r k : ℕ)) := mul_le_mul_of_nonneg_left (mul_le_mul a d (by positivity) (by positivity)) (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_right b (by positivity)
end
/-! ### `prd` -/
theorem w2_ge {q a h r k : ℕ} (hr : r + k ≤ q) : ((a : ℚ) / 16) ^ r * ((h : ℚ) / 16) ^ k / (r ! * k !) * 2 ^ 56 ≤ (get 0 (get [] (w2 q a h) r) k : ℕ) := by
  unfold w2
  rw [get_tab _ _ (show r < Nat.succ q by omega), get_tab _ _ (show k < Nat.succ (q -. r) by nrm; omega)]
  refine cl_ge (by nrm; rw [fct_eq, fct_eq]; positivity) (le_of_eq ?_)
  nrm; rw [fct_eq, fct_eq, div_pow, div_pow]; push_cast; have := f0 r; have := f0 k; rw [pow_add]; field_simp; norm_num
/-- The tables for the cells `c`. -/
def vC (q K : ℕ) (P : P512K.T3) (c : CeN) : P512K.T3 := cond (Nat.beq K 0) (vT0 320 c.b c.h (cM c) q P) (vT 320 c.b c.h (cM c) q P)
theorem WV_ok {q K e n : ℕ} {P : P512K.T3} {c : CeN} (hq : q ≤ 28) (hK : K = 28 ∨ K = 0 ∧ c.cc = 0) (hP : bd3 n P = true) (m0 : 0 < cM c) (hn : n * cM c ^ 28 < 2 ^ 320) (hV : bd3 (2 ^ 72) (vC q K P c) = true) : WV q K e (tabQ P e) c (w2 q (cM c) c.cc) (vC q K P c) where
  c0 := hK.imp_right And.right
  wk r k h := w2_ge h
  b x r k := bd3_ok hV x r k
  n := tq_nn P e
  vk x r k h hk := by
    have a := av_ok (w := 320) (b := c.b) (h := c.h) (e := e) rfl hP hq (show c.b + c.h ≤ cM c by unfold cM; omega) m0 hn h
    rw [← le_div_iff₀ (by positivity)]
    unfold vC
    rcases hK with hK | ⟨hK, -⟩
    · subst hK; exact a.1
    · subst hK; exact a.2 (by omega)
theorem cls_pP {q go K e : ℕ} {P : Tab} {c : CeN} {w : P512K.T2} {V : P512K.T3} (hq : q ≤ 28) (g0 : 0 < go) (h : WV q K e P c w V) (s1 : Finset L16) (G : List (ℕ × List ℕ)) (L1 : L16 → ℕ → ℕ → ℚ) (hC : Cls s1 G L1) :
    (∑ e ∈ s1, bin2 q (pB q (go * 2) (L1 e) (pV' P go c))) * 2 ^ (168 + 2 * e) ≤ Un q go * (an (fun a => a.1 *. pP q K w V a.2) G 0 : ℕ) := by
  have p := Un_pos q g0
  generalize hT : (2 : ℚ) ^ (168 + 2 * e) = X at *
  have a := cls_le (w := fun A => pP q K w V A) (t := X / Un q go) hC (v := fun e => bin2 q (pB q (go * 2) (L1 e) (pV' P go c))) fun e' _ A hA => by
    have y := pP_ok hq g0 h hA
    rw [hT] at y
    rw [mul_div_assoc', div_le_iff₀' p]; exact y
  rwa [mul_div_assoc', div_le_iff₀' p] at a
theorem prd_ok {q go K e n : ℕ} {P : P512K.T3} {T : P512K.T2} {cS cP cQ : CeN} {Gs : List (List (ℕ × List ℕ) × List (ℕ × List ℕ))} {k : ℕ → List ℕ → Bool} (hq : q ≤ 28) (g0 : 0 < go)
    (h : prd q go K e P T cS cP cQ Gs k = true) (hP : bd3 n P = true) (hc : ∀ c, c = cS ∨ c = cP ∨ c = cQ → (K = 28 ∨ K = 0 ∧ c.cc = 0) ∧ 0 < cM c ∧ n * cM c ^ 28 < 2 ^ 320) :
    ∃ vS vG, k vS vG = true ∧ (∀ (S : Finset L16) (F : L16 → Tb3), Mat T (fun N x z => ∑ e ∈ S, F e N x z) → (∑ i ∈ S, bin1 q (tB q (go * 2) (F i) (pV' (tabQ P e) go cS))) * 2 ^ XS ≤ Un q go * vS) ∧
      ∀ i < Gs.length, ∀ (s1 s2 : Finset L16) (L1 L2 : L16 → ℕ → ℕ → ℚ), Cls s1 (get ([], []) Gs i).1 L1 → Cls s2 (get ([], []) Gs i).2 L2 →
        (((go - 1 : ℕ) : ℚ) * ∑ i ∈ s1, bin2 q (pB q (go * 2) (L1 i) (pV' (tabQ P e) go cP)) + go * ∑ i ∈ s2, bin2 q (pB q (go * 2) (L2 i) (pV' (tabQ P e) go cQ))) * 2 ^ XS ≤ Un q go * get 0 vG i := by
  unfold prd at h
  dsimp only at h
  rw [fN_eq, fLL_eq, fL3_eq] at h
  obtain ⟨hS, h⟩ := cnd h
  rw [fN_eq, fLL_eq, fL3_eq] at h
  obtain ⟨hP', h⟩ := cnd h
  rw [fN_eq, fLL_eq, fL3_eq] at h
  obtain ⟨hQ, h⟩ := cnd h
  rw [fN_eq, fL_eq] at h
  have wv : ∀ c, c = cS ∨ c = cP ∨ c = cQ → bd3 (2 ^ 72) (vC q K P c) = true → WV q K e (tabQ P e) c (w2 q (cM c) c.cc) (vC q K P c) := fun c h h' => WV_ok hq (hc c h).1 hP (hc c h).2.1 (hc c h).2.2 h'
  have wS := wv cS (by simp) hS
  have wP := wv cP (by simp) hP'
  have wQ := wv cQ (by simp) hQ
  have p := Un_pos q g0
  refine ⟨_, _, h, fun S F hT => ?_, fun i hi s1 s2 L1 L2 C1 C2 => ?_⟩
  · rw [← div_le_iff₀' p, mul_div_right_comm]
    refine rs_ge ?_
    rw [← mul_div_right_comm, div_le_iff₀' p]
    exact pS_ok hq g0 wS hT
  · rw [gmp _ ([], []) 0 hi]
    have x := mul_le_mul_of_nonneg_left (cls_pP hq g0 wP s1 _ L1 C1) (Nat.cast_nonneg (α := ℚ) (go - 1))
    have y := mul_le_mul_of_nonneg_left (cls_pP hq g0 wQ s2 _ L2 C2) (Nat.cast_nonneg (α := ℚ) go)
    rw [← div_le_iff₀' p, mul_div_right_comm]
    refine rs_ge ?_
    rw [← mul_div_right_comm, div_le_iff₀' p]
    have e1 : ∀ A B : ℕ, (((go -. 1) *. A +. go *. B : ℕ) : ℚ) = ((go - 1 : ℕ) : ℚ) * A + go * B := fun A B => by nrm; push_cast; rfl
    refine le_trans (le_of_eq ?_) ((add_le_add x y).trans_eq ?_)
    · change _ * 2 ^ (168 + 2 * e) = _; ring
    · rw [e1, mul_add, mul_left_comm, mul_left_comm (go : ℚ)]; rfl
end P512Z
