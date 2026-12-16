-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.S2795.PairKSb
import ShrincsGolfCandidate.S2795.PairKRun
/-! # Programs for rounds 0 and 1 are right: the other leaves of one group (`PairKSc.lean`) -/
namespace P512K
open P512S Finset PowerSeries P512P
open P512G hiding cond_ble an_eq
open scoped Nat
set_option exponentiation.threshold 100000
theorem gmp {α β : Type} (f : α → β) (d : α) (d' : β) {l : List α} {i : ℕ} (h : i < l.length) : get d' (mp f l) i = f (get d l i) := by
  rw [get_eq, get_eq, mp_eq, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem h]; rfl
theorem tab_len {α : Type} (n : ℕ) (f : ℕ → α) : (tab n f).length = n := by rw [tab_map]; simp
theorem qT_len (q : ℕ) (K : P512K.T3) (w : List ℕ) : (qT q K w).length = q + 1 := by unfold qT; rw [fL_eq]; exact tab_len _ _
theorem dv_le {a b e : ℕ} {v : ℚ} (h : v * 2 ^ a ≤ b) (e1 : a = e) : v ≤ b / 2 ^ e := by subst e1; rwa [le_div_iff₀ (by positivity)]
/-- Entry `x + y ≤ q` of a family literal. -/
theorem fE {q m g : ℕ} {f : PD0.FamL} (hb : bd2 m f.E = true) : ∀ y y', y + y' ≤ q → 0 ≤ (famQ f g).E y y' ∧ (famQ f g).E y y' * 2 ^ (2 * g) ≤ get 0 (get [] f.E y) y' ∧ get 0 (get [] f.E y) y' ≤ m := fun y y' _ =>
  ⟨by unfold famQ; positivity, le_of_eq (div_mul_cancel₀ _ (by positivity)), bd2_ok hb _ _⟩
/-! ### Merge families -/
theorem fF2_ok {q g : ℕ} {f : PD0.FamL} {K1 P : P512K.T3} {K : ℕ → ℕ → ℕ → ℚ} (k0 : ∀ a b x, 0 ≤ K a b x) (hK : ∀ a b x, a + b ≤ 28 → x ≤ a + b → K a b x ≤ rd3 K1 a b x / 2 ^ 40) (hq : q ≤ 28)
    (hP : P = kE q K1 (tab (Nat.succ q) fun k => cl (f.e0 ^. k *. 2 ^. 24) (2 ^. (16 *. k)))) (hb : bd3 (2 ^ 80) P = true) (he : bd (2 ^ 120) (eL q (fG f) (2 ^. 19)) = true) (hE : bd2 (2 ^ 116) f.E = true) {x z H : ℕ} (hx : x + z + H ≤ q) :
    tri H (1 / 16) (1 / 16) ((12 * ((fU f : ℚ) / 2 ^ 19) + 2 * (famQ f g).v) / 16) (fun j k => mrg K (famQ f g) x j z k) ≤
      (g3 (fF2 q f.E (qT q P (tab (Nat.succ q) fun j => cl (2 ^. 48) (fct j))) (pk B9 (eL q (fG f) (2 ^. 19)))) x z H : ℚ) / 2 ^ (2 * g + 60) := by
  set Q := qT q P (tab (Nat.succ q) fun j => cl (2 ^. 48) (fct j)) with hQ
  have Qp : ∀ x ≤ q, ∀ y ≤ q, PP B9 q (2 ^ 128) (2 ^ 112) (get 0 (get [] Q x) y) (qS q K (famQ f g).e0 x y) := fun x hx y hy => kE_pp rfl k0 hK hq hP hb hx hy
  have hg : ((16 : ℚ) * ((12 * ((fU f : ℚ) / 2 ^ 19) + 2 * (famQ f g).v) / 16)) = (fG f : ℕ) / (2 ^. 19 : ℕ) := by
    have e : fG f = 12 * fU f + 2 * (7 * f.e0 + f.be) := rfl
    rw [e, show (2 ^. 19 : ℕ) = 2 ^ 19 from rfl]; unfold Fam.v famQ; push_cast; ring
  have ep := eL_pp (B := B9) (γ := (fG f : ℕ) / (2 ^. 19 : ℕ)) (by norm_num) rfl he
  have p1 := mS_pp (fun y hy => eS_pp (fun y hy => Qp x (by omega) y hy) (by positivity) (fE (g := g) hE) hy) (fun y hy => Qp z (by omega) y hy) (by positivity) rfl (by
    rw [B9e]; calc (q + 1) * ((q + 1) * (2 ^ 116 * 2 ^ 128) * 2 ^ 128) ≤ 29 * (29 * (2 ^ 116 * 2 ^ 128) * 2 ^ 128) := by gcongr <;> omega
      _ < 2 ^ 640 := by norm_num)
  have p2 := p1.mul ep (by positivity) (by
    rw [B9e]; calc (q + 1) * ((q + 1) * ((q + 1) * ((q + 1) * (2 ^ 116 * 2 ^ 128) * 2 ^ 128)) * 2 ^ 120) ≤ 29 * (29 * (29 * (29 * (2 ^ 116 * 2 ^ 128) * 2 ^ 128)) * 2 ^ 120) := by gcongr <;> omega
      _ < 2 ^ 640 := by norm_num)
  have p3 := p2.read (by
    rw [B9e]; calc (q + 1) * ((q + 1) * ((q + 1) * ((q + 1) * (2 ^ 116 * 2 ^ 128) * 2 ^ 128)) * 2 ^ 120) ≤ 29 * (29 * (29 * (29 * (2 ^ 116 * 2 ^ 128) * 2 ^ 128)) * 2 ^ 120) := by gcongr <;> omega
      _ < 2 ^ 640 := by norm_num) (show H ≤ q by omega)
  have r : g3 (fF2 q f.E Q (pk B9 (eL q (fG f) (2 ^. 19)))) x z H = cl (mS q (w9 *. Nat.succ q) (eS q f.E (get [] Q x)) (get [] Q z) * pk B9 (eL q (fG f) (2 ^. 19)) % B9 ^ (q + 1) / B9 ^ H % B9 * H !) (2 ^ (220 + 4 * H)) := by
    unfold g3 fF2
    rw [fN_eq, fLL_eq, get_tab _ _ (show x < Nat.succ q by omega)]
    nrm
    rw [get_tab _ _ (by omega), fN_eq, get_tab _ _ (by omega), sl_eq, fct_eq, gmp (eS q f.E) [] [] (by rw [hQ, qT_len]; omega)]
    have := mT_eq q (mS q (w9 * (q + 1)) (eS q f.E (get [] Q x)) (get [] Q z)) (pk B9 (eL q (fG f) (2 ^. 19)))
    exact congrArg (fun N => cl (N / B9 ^ H % B9 * H !) (2 ^ (220 + 4 * H))) this
  rw [r, show (1 : ℚ) / 16 = 1 / 16 * 1 by ring, show ((12 * ((fU f : ℚ) / 2 ^ 19) + 2 * (famQ f g).v) / 16) = 1 / 16 * (16 * ((12 * ((fU f : ℚ) / 2 ^ 19) + 2 * (famQ f g).v) / 16)) by ring, tri_scale, tri_ps, hg]
  have sr : coeff H (g2 1 1 (fun j k => mrg K (famQ f g) x j z k) * ex ((fG f : ℕ) / (2 ^. 19 : ℕ))) = coeff H ((∑ y ∈ range (q + 1), (∑ y_1 ∈ range (q - y + 1), C ((famQ f g).E y_1 y) * qS q K (famQ f g).e0 x y_1) * qS q K (famQ f g).e0 z y) * ex ((fG f : ℕ) / (2 ^. 19 : ℕ))) := by
    rw [cm, cm]
    refine sum_congr rfl fun i hi => ?_
    rw [qS_le (q := q) (by have := mem_range.mp hi; omega)]; rfl
  rw [sr, le_div_iff₀ (by positivity)]
  refine cl_ge (by positivity) ?_
  push_cast at p3 ⊢
  have h0 : (0 : ℚ) ≤ (H ! : ℕ) := by positivity
  have t := mul_le_mul_of_nonneg_right p3 h0
  refine le_trans (le_of_eq ?_) t
  rw [show (2 : ℚ) ^ (2 * g + 60) = 2 ^ (2 * g) * 2 ^ 60 by rw [pow_add], show (2 : ℚ) ^ (220 + 4 * H) = 2 ^ 220 * 16 ^ H by rw [pow_add, pow_mul]; norm_num, div_pow, one_pow]
  generalize coeff H (_ : PS) = c
  have : (16 : ℚ) ^ H ≠ 0 := by positivity
  field_simp
theorem pw_ge {q n d k : ℕ} {v : ℚ} (hd : 0 < d) (hv : v = n / d) (hk : k ≤ q) : v ^ k ≤ get 0 (pwL q n d) k / 2 ^ 60 := by
  unfold pwL
  rw [get_tab _ _ (Nat.lt_succ_of_le hk), le_div_iff₀ (by positivity)]
  refine cl_ge (by nrm; positivity) (le_of_eq ?_)
  nrm; rw [hv, div_pow]; push_cast; field_simp; norm_num
/-- Weights of a merge family. -/
theorem fU_ok (f : PD0.FamL) (g : ℕ) : (famQ f g).u ≤ (fU f : ℚ) / 2 ^ 19 ∧ (famQ f g).v ≤ 1229 / 1024 * ((fU f : ℚ) / 2 ^ 19) := by
  have e : fU f = max (7 * f.e0 + f.e1) (cl ((7 * f.e0 + f.be) * 1024) 1229) := mx_eq _ _
  have a : ((7 * f.e0 + f.e1 : ℕ) : ℚ) ≤ fU f := by rw [e]; exact_mod_cast le_max_left _ _
  have b : ((cl ((7 * f.e0 + f.be) * 1024) 1229 : ℕ) : ℚ) ≤ fU f := by rw [e]; exact_mod_cast le_max_right _ _
  have c := cl_le (n := (7 * f.e0 + f.be) * 1024) (d := 1229) (by norm_num)
  push_cast at a c
  unfold Fam.u Fam.v famQ
  constructor
  · dsimp only; rw [show (7 * ((f.e0 : ℚ) / 2 ^ 16) + f.e1 / 2 ^ 16) / 8 = (7 * f.e0 + f.e1) / 2 ^ 19 by ring]; exact dv2 _ a
  · dsimp only; have := c.trans b; rw [div_le_iff₀ (by norm_num)] at this; linarith
theorem mul3 {a b c A B C : ℚ} (ha : a ≤ A) (hb : b ≤ B) (hc : c ≤ C) (a0 : 0 ≤ a) (b0 : 0 ≤ b) (c0 : 0 ≤ c) : a * b * c ≤ A * B * C :=
  mul_le_mul (mul_le_mul ha hb b0 (a0.trans ha)) hc c0 (mul_nonneg (a0.trans ha) (b0.trans hb))
end P512K
