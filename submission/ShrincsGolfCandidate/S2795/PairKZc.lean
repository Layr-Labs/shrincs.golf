import ShrincsGolfCandidate.S2795.PairKZb
/-! # Round 0 of the pair table, kernel program: merge forms, programs (`PairKZc.lean`) -/
namespace P512Z
open P512S hiding cm
open Finset PowerSeries P512P P512K
open P512G hiding cond_ble an_eq g2
open scoped Nat
set_option exponentiation.threshold 100000
theorem pE' {q m : ℕ} {E : P512K.T2} (hb : bd2 m E = true) (s : ℕ) : ∀ y y', y + y' ≤ q → 0 ≤ eQ E s y y' ∧ eQ E s y y' * 2 ^ s ≤ (get 0 (get [] E y) y' : ℕ) ∧ get 0 (get [] E y) y' ≤ m := fun y y' _ =>
  ⟨by unfold eQ; positivity, le_of_eq (div_mul_cancel₀ _ (by positivity)), bd2_ok hb _ _⟩
theorem kQ_nn (K : P512K.T3) (a b y : ℕ) : 0 ≤ kQ K a b y := by unfold kQ; positivity
theorem eQ_nn (E : P512K.T2) (s y y' : ℕ) : 0 ≤ eQ E s y y' := by unfold eQ; positivity
/-- Scale `2 ^ (40 + 48)`. -/
theorem Q_ok {q b x y : ℕ} {K : P512K.T3} (hK : bd3 (2 ^ 60) K = true) (hw : bd (2 ^ 48) (tab (Nat.succ q) fun j => cl (b ^. j *. 2 ^. 48) (16 ^. j *. fct j)) = true) (hx : x ≤ q) (hy : y ≤ q) :
    PP B9 q (2 ^ 108) (2 ^ 88) (get 0 (get [] (qT q K (tab (Nat.succ q) fun j => cl (b ^. j *. 2 ^. 48) (16 ^. j *. fct j))) x) y) (qs q (b / 16) (kQ K) x y) := by
  refine qT_pp hx hy (fun j hj => ?_) fun j hj => by rw [qs, coeff_mk, if_neg hj]
  rw [get_tab _ _ (show j < Nat.succ q by omega), qs, coeff_mk, if_pos hj]
  refine ⟨(Nat.mul_le_mul (bd3_ok hK _ _ _) (bd_tab hw j (by omega))).trans (by norm_num), mul_nonneg (by positivity) (kQ_nn _ _ _ _), ?_⟩
  have := wj_ge b j
  unfold kQ
  rw [Nat.cast_mul]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left this (Nat.cast_nonneg (α := ℚ) (rd3 K x j y)))
  have := f0 j; field_simp
section
variable {q s e : ℕ} {β γ : ℚ} {K : P512K.T3} {E Q : P512K.T2}
variable (hq : q ≤ 28) (hE : bd2 (2 ^ 112) E = true) (hQ : ∀ x ≤ q, ∀ y ≤ q, PP B9 q (2 ^ 108) (2 ^ 88) (get 0 (get [] Q x) y) (qs q β (kQ K) x y)) (he : PP B9 q (2 ^ 100) (2 ^ 56) e (ex γ))
include hq hE
theorem mS_ok {m n k : ℕ} {t : ℚ} {N N' : List ℕ} {P P' : ℕ → PS} (hN : ∀ y ≤ q, PP B9 q m t (get 0 N y) (P y)) (hN' : ∀ y ≤ q, PP B9 q n t (get 0 N' y) (P' y)) (t0 : 0 ≤ t) (hk : 29 * (29 * (29 * (2 ^ 112 * m) * n)) ≤ k) (hB : k < B9) :
    PP B9 q k (2 ^ s * t * t) (mS q (w9 *. Nat.succ q) (eS q E N) N') (sE q (eQ E s) P P') := by
  have a : (q + 1) * ((q + 1) * (2 ^ 112 * m) * n) ≤ 29 * (29 * (2 ^ 112 * m) * n) := by gcongr <;> omega
  have b : (q + 1) * ((q + 1) * ((q + 1) * (2 ^ 112 * m) * n)) ≤ k := le_trans (by gcongr <;> omega) hk
  exact (mS_pp (fun y hy => eS_pp hN t0 (pE' hE s) hy) hN' t0 rfl (lt_of_le_of_lt (a.trans ((Nat.le_mul_of_pos_left _ (by norm_num)).trans hk)) hB)).mono b
include hQ he
/-- Two groups. -/
theorem fP_ok {A : List ℕ} {L : ℕ → ℕ → ℚ} (hA : Ser A L) : coeff q (sE q (eQ E s) (fun y => ∑ x ∈ range (q + 1), aS L x * qs q β (kQ K) x y) (fun y => ∑ x ∈ range (q + 1), aS L x * qs q β (kQ K) x y) * ex γ) * 2 ^ (344 + s) ≤ fP q (w9 *. Nat.succ q) e E A Q := by
  have p : ∀ y ≤ q, PP B9 q (2 ^ 198) (2 ^ 144) (get 0 (pyL q (w9 *. Nat.succ q) A Q) y) (∑ x ∈ range (q + 1), aS L x * qs q β (kQ K) x y) := fun y hy => by
    unfold pyL; rw [get_tab _ _ (Nat.lt_succ_of_le hy)]
    refine psum (m := 2 ^ 193) (fun x hx => ?_) hq (by norm_num)
    have := pmulL (n := 2 ^ 193) hq (hA x (by omega)) (hQ x hx y hy) (by positivity) (by rw [B9e]; norm_num) (by norm_num) (by rw [B9e]; norm_num)
    rwa [← pow_add] at this
  have p2 := mS_ok (s := s) (k := 2 ^ 523) hq hE p p (by positivity) (by norm_num) (by rw [B9e]; norm_num)
  have p3 := (pmul (n := 2 ^ 628) hq p2 he (by positivity) (by norm_num) (by rw [B9e]; norm_num)).top (by rw [B9e]; norm_num)
  unfold fP; rw [fL_eq, fL_eq, tp_eq]
  refine le_trans (le_of_eq ?_) p3
  rw [pow_add]; ring
/-- One group. -/
theorem fS_ok {T : P512K.T2} {F : Tb3} (hT : Two T F) (hl : Q.length = q + 1) : coeff q ((∑ x ∈ range (q + 1), ∑ z ∈ range (q - x + 1), tS F x z * sE q (eQ E s) (qs q β (kQ K) x) (qs q β (kQ K) z)) * ex γ) * 2 ^ (288 + s) ≤ fS q (w9 *. Nat.succ q) e E T Q := by
  have p : ∀ x ≤ q, ∀ z ≤ q - x, PP B9 q (2 ^ 433) (2 ^ 56 * (2 ^ s * 2 ^ 88 * 2 ^ 88)) (mT (w9 *. Nat.succ q) (get 0 (get [] T x) z) (md (w9 *. Nat.succ q) (mS q (w9 *. Nat.succ q) (get [] (mp (eS q E) Q) x) (get [] Q z)))) (tS F x z * sE q (eQ E s) (qs q β (kQ K) x) (qs q β (kQ K) z)) := fun x hx z hz => by
    have p2 := mS_ok (s := s) (k := 2 ^ 343) hq hE (hQ x hx) (hQ z (by omega)) (by positivity) (by norm_num) (by rw [B9e]; norm_num)
    rw [gmp (eS q E) [] [] (by omega), md_eq, show (2 : ℕ) ^ (w9 *. Nat.succ q) = B9 ^ (q + 1) by rw [B9e, ← pow_mul]; rfl, pmod p2 (by rw [B9e]; norm_num)]
    exact pmulL hq (hT x z (by omega)) p2 (by positivity) (by rw [B9e]; norm_num) (by norm_num) (by rw [B9e]; norm_num)
  have p1 := psum (n := 2 ^ 443) (fun x hx => psum (n := 2 ^ 438) (p x hx) (by omega) (by norm_num)) hq (by norm_num)
  have p3 := (pmul (n := 2 ^ 548) hq p1 he (by positivity) (by norm_num) (by rw [B9e]; norm_num)).top (by rw [B9e]; norm_num)
  unfold fS; rw [fLL_eq, tp_eq]
  refine le_trans (le_of_eq ?_) p3
  rw [pow_add]; ring
end
/-! ### The sums of `r0B` -/
section
variable {q go s m : ℕ} {f : Fm0} {K : P512K.T3} {E : P512K.T2} {b τ ν : ℚ}
variable (hq : q ≤ 28) (g0 : 0 < go) (b0 : 0 ≤ b) (c0 : 0 ≤ (τ * f.t + ν * f.v) / 16) (hV : VOk q f K E m s)
include hq g0 b0 c0 hV
theorem tB_le {T : P512K.T2} {ι : Type} {S : Finset ι} {F : ι → Tb3} (hT : Two T fun N x z => ∑ e ∈ S, F e N x z) : ∑ e ∈ S, bin1 q (tB q (go * 2) (F e) (fmV f (32 * go) b τ ν)) ≤
    Un q go * (m * coeff q ((∑ x ∈ range (q + 1), ∑ z ∈ range (q - x + 1), tS (fun N x z => ∑ e ∈ S, F e N x z) x z * sE q (eQ E s) (qs q (b / 16) (kQ K) x) (qs q (b / 16) (kQ K) z)) * ex ((τ * f.t + ν * f.v) / 16))) := by
  rw [tB_sum, tB_ps fun x z R _ => fmV_ps g0 f b τ ν x z R, ← mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Un_pos q g0).le
  rw [← C_cm, sum_mul, mul_sum, map_sum, map_sum]
  refine sum_le_sum fun x hx => ?_
  rw [sum_mul, mul_sum, map_sum, map_sum]
  refine sum_le_sum fun z hz => ?_
  have hx := mem_range.mp hx; have hz := mem_range.mp hz
  refine (low_le (n := x + z) (fun i hi => hT.nn (by omega) (by omega)) (tS_low _ x z) fun i hi => Gf_le (by positivity) c0 hV hi).trans_eq ?_
  congr 1; ring
theorem pB_le {A : List ℕ} {L : ℕ → ℕ → ℚ} (hA : Ser A L) : bin2 q (pB q (go * 2) L (fmV f (32 * go) b τ ν)) ≤
    Un q go * (m * coeff q (sE q (eQ E s) (fun y => ∑ x ∈ range (q + 1), aS L x * qs q (b / 16) (kQ K) x y) (fun y => ∑ x ∈ range (q + 1), aS L x * qs q (b / 16) (kQ K) x y) * ex ((τ * f.t + ν * f.v) / 16))) := by
  rw [pB_ps fun x z R _ => fmV_ps g0 f b τ ν x z R, ← mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Un_pos q g0).le
  have e2 : C (m : ℚ) * (sE q (eQ E s) (fun y => ∑ x ∈ range (q + 1), aS L x * qs q (b / 16) (kQ K) x y) (fun y => ∑ x ∈ range (q + 1), aS L x * qs q (b / 16) (kQ K) x y) * ex ((τ * f.t + ν * f.v) / 16)) =
      ∑ x ∈ range (q + 1), ∑ z ∈ range (q + 1), aS L x * (aS L z * (C (m : ℚ) * sE q (eQ E s) (qs q (b / 16) (kQ K) x) (qs q (b / 16) (kQ K) z) * ex ((τ * f.t + ν * f.v) / 16))) := by
    rw [sE_bil, sum_mul, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_mul, mul_sum]
    exact sum_congr rfl fun z _ => by ring
  rw [← C_cm, e2, pS_cut, pS_cut, map_sum, map_sum]
  refine sum_le_sum fun x hx => ?_
  rw [map_sum, map_sum]
  refine sum_le_sum fun z hz => ?_
  have hx := mem_range.mp hx; have hz := mem_range.mp hz
  rw [← mul_assoc, ← mul_assoc]
  exact low_le (n := x + z) (mul_nn (fun i hi => hA.nn (by omega) (by omega)) fun i hi => hA.nn (by omega) (by omega)) (aa_low L x z) fun i hi => Gf_le (by positivity) c0 hV hi
end
/-! ### `frm` -/
/-- The value of form `f` for the cells `c`. -/
def fV' (f : Fm0) (go : ℕ) (c : CeN) : ℕ → ℕ → ℕ → ℚ := fmV f (32 * go) (c.b : ℕ) (c.cc + 2 * c.h : ℕ) (c.o : ℕ)
theorem ga_eq {f : Fm0} {t v : ℕ} (ht : f.t = t / 1024) (hv : f.v = v / 1024) (c : CeN) : (((c.cc + 2 * c.h : ℕ) : ℚ) * f.t + (c.o : ℕ) * f.v) / 16 = ((c.cc +. 2 *. c.h) *. t +. c.o *. v : ℕ) / (16384 : ℕ) := by
  nrm; rw [ht, hv]; push_cast; ring
theorem up1 {u c x n X : ℚ} (u0 : 0 ≤ u) (h1 : x ≤ u * c) (h2 : c * X ≤ n) (X0 : 0 ≤ X) : x * X ≤ u * n :=
  (mul_le_mul_of_nonneg_right h1 X0).trans ((le_of_eq (mul_assoc _ _ _)).trans (mul_le_mul_of_nonneg_left h2 u0))
theorem cls_fP {q go m s e : ℕ} {K : P512K.T3} {E Q : P512K.T2} {c : CeN} {f : Fm0} (hq : q ≤ 28) (g0 : 0 < go) (m0 : 0 < m) (c0 : 0 ≤ (((c.cc + 2 * c.h : ℕ) : ℚ) * f.t + (c.o : ℕ) * f.v) / 16) (hE : bd2 (2 ^ 112) E = true) (hV : VOk q f K E m s)
    (hQ : ∀ x ≤ q, ∀ y ≤ q, PP B9 q (2 ^ 108) (2 ^ 88) (get 0 (get [] Q x) y) (qs q ((c.b : ℕ) / 16) (kQ K) x y)) (he : PP B9 q (2 ^ 100) (2 ^ 56) e (ex ((((c.cc + 2 * c.h : ℕ) : ℚ) * f.t + (c.o : ℕ) * f.v) / 16)))
    (s1 : Finset L16) (G : List (ℕ × List ℕ)) (L1 : L16 → ℕ → ℕ → ℚ) (hC : Cls s1 G L1) : (∑ e ∈ s1, bin2 q (pB q (go * 2) (L1 e) (fV' f go c))) * 2 ^ (344 + s) ≤ Un q go * (m * (an (fun a => a.1 *. fP q (w9 *. Nat.succ q) e E a.2 Q) G 0 : ℕ)) := by
  have p : (0 : ℚ) < Un q go * m := mul_pos (Un_pos q g0) (Nat.cast_pos.mpr m0)
  generalize hT : (2 : ℚ) ^ (344 + s) = X at *
  have X0 : 0 ≤ X := by rw [← hT]; positivity
  have a := cls_le (w := fun A => fP q (w9 *. Nat.succ q) e E A Q) (t := X / (Un q go * m)) hC (v := fun e => bin2 q (pB q (go * 2) (L1 e) (fV' f go c))) fun e' _ A hA => by
    have x := pB_le hq g0 (Nat.cast_nonneg c.b) c0 hV hA
    have y := fP_ok (s := s) hq hE hQ he hA
    rw [hT] at y
    rw [mul_div_assoc', div_le_iff₀ p]
    exact (up1 p.le (x.trans_eq (mul_assoc _ _ _).symm) y X0).trans_eq (mul_comm _ _)
  rw [mul_div_assoc', div_le_iff₀ p] at a
  exact a.trans_eq (by ring)
theorem frm_ok {q go t v m s : ℕ} {K : P512K.T3} {E T : P512K.T2} {cS cP cQ : CeN} {Gs : List (List (ℕ × List ℕ) × List (ℕ × List ℕ))} {k : ℕ → List ℕ → Bool} {f : Fm0} (hq : q ≤ 28) (g0 : 0 < go) (m0 : 0 < m)
    (h : frm q go (w9 *. Nat.succ q) K E T t v m s cS cP cQ Gs k = true) (hK : bd3 (2 ^ 60) K = true) (hE : bd2 (2 ^ 112) E = true) (hV : VOk q f K E m s) (ht : f.t = t / 1024) (hv : f.v = v / 1024) (bS : cS.b = go - 1) (bP : cP.b = go - 2) (bQ : cQ.b = go - 1) :
    ∃ vS vG, k vS vG = true ∧ (∀ (S : Finset L16) (F : L16 → Tb3), Two T (fun N x z => ∑ e ∈ S, F e N x z) → (∑ e ∈ S, bin1 q (tB q (go * 2) (F e) (fV' f go cS))) * 2 ^ XS ≤ Un q go * vS) ∧
      ∀ i < Gs.length, ∀ (s1 s2 : Finset L16) (L1 L2 : L16 → ℕ → ℕ → ℚ), Cls s1 (get ([], []) Gs i).1 L1 → Cls s2 (get ([], []) Gs i).2 L2 →
        (((go - 1 : ℕ) : ℚ) * ∑ e ∈ s1, bin2 q (pB q (go * 2) (L1 e) (fV' f go cP)) + go * ∑ e ∈ s2, bin2 q (pB q (go * 2) (L2 e) (fV' f go cQ))) * 2 ^ XS ≤ Un q go * get 0 vG i := by
  unfold frm at h
  rw [fL_eq, fL_eq] at h
  obtain ⟨h1, h⟩ := cnd h
  obtain ⟨h2, h⟩ := cnd h
  rw [fLL_eq, fLL_eq] at h
  dsimp only at h
  rw [fL_eq] at h
  obtain ⟨eS, h⟩ := cnd h
  rw [fN_eq, fL_eq] at h
  obtain ⟨eP, h⟩ := cnd h
  rw [fN_eq, fL_eq] at h
  obtain ⟨eQ', h⟩ := cnd h
  rw [fN_eq, fN_eq, fL_eq] at h
  have u0 := (Un_pos q g0).le
  have ep : ∀ c : CeN, bd (2 ^. 100) (eL q ((c.cc +. 2 *. c.h) *. t +. c.o *. v) 16384) = true → PP B9 q (2 ^ 100) (2 ^ 56) (pk B9 (eL q ((c.cc +. 2 *. c.h) *. t +. c.o *. v) 16384)) (ex ((((c.cc + 2 * c.h : ℕ) : ℚ) * f.t + (c.o : ℕ) * f.v) / 16)) := fun c h => eL_pp (by norm_num) (ga_eq ht hv c) h
  have c0 : ∀ c : CeN, 0 ≤ (((c.cc + 2 * c.h : ℕ) : ℚ) * f.t + (c.o : ℕ) * f.v) / 16 := fun c => by rw [ga_eq ht hv]; positivity
  have Q1 := fun x hx y hy => Q_ok (x := x) (y := y) hK h1 hx hy
  have Q2 := fun x hx y hy => Q_ok (x := x) (y := y) hK h2 hx hy
  refine ⟨_, _, h, fun S F hT => ?_, fun i hi s1 s2 L1 L2 C1 C2 => ?_⟩
  · have x := tB_le (s := s) (m := m) (K := K) (E := E) hq g0 (b := (cS.b : ℕ)) (by positivity) (c0 cS) hV hT
    have y := fS_ok (s := s) (β := (cS.b : ℕ) / 16) hq hE (by rw [bS]; exact Q1) (ep cS eS) hT (qT_len _ _ _)
    refine up1 u0 x (rs_ge ?_) (by positivity)
    rw [mul_assoc]; nrm; rw [Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left y (Nat.cast_nonneg _)
  · rw [gmp _ ([], []) 0 hi]
    have x := cls_fP hq g0 m0 (c0 cP) hE hV (by rw [bP]; exact Q2) (ep cP eP) s1 _ L1 C1
    have y := cls_fP hq g0 m0 (c0 cQ) hE hV (by rw [bQ]; exact Q1) (ep cQ eQ') s2 _ L2 C2
    have x := mul_le_mul_of_nonneg_left x (Nat.cast_nonneg (α := ℚ) (go - 1))
    have y := mul_le_mul_of_nonneg_left y (Nat.cast_nonneg (α := ℚ) go)
    have p := Un_pos q g0
    rw [← div_le_iff₀' p, mul_div_right_comm]
    refine rs_ge ?_
    rw [← mul_div_right_comm, div_le_iff₀' p]
    simp only [Nat.mul_eq, Nat.add_eq, Nat.sub_eq, Nat.succ_eq_add_one] at x y ⊢
    push_cast
    refine le_trans (le_of_eq ?_) ((add_le_add x y).trans_eq ?_) <;> ring
end P512Z
