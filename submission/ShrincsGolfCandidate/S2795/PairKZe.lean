-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.S2795.PairKZd
/-! # Round 0 of the pair table, kernel program: same leaf (`PairKZe.lean`) -/
namespace P512Z
open P512S hiding cm gU
open P512P
open Finset PowerSeries P512K
open P512G hiding cond_ble an_eq g2 uP
open scoped Nat
set_option exponentiation.threshold 100000
/-- Coefficients up to `q - n`. -/
noncomputable def lo (q n : ℕ) (p : PS) : PS := mk fun s => if n + s ≤ q then coeff s p else 0
theorem tri_go {go : ℕ} (g0 : 0 < go) (a h o : ℚ) (F : ℕ → ℕ → ℚ) (R : ℕ) : tri R (a / (32 * go)) (h / (32 * go)) (o / (32 * go)) F = (1 / (go * 2 : ℕ)) ^ R * (R ! * coeff R (g2 (a / 16) (h / 16) F * ex (o / 16))) := by
  have g1 : (go : ℚ) ≠ 0 := by positivity
  rw [← tri_ps, ← tri_scale]
  congr 1 <;> push_cast <;> field_simp <;> ring
theorem g2_lo {q n i : ℕ} {a h o : ℚ} {F F' : ℕ → ℕ → ℚ} (a0 : 0 ≤ a) (h0 : 0 ≤ h) (o0 : 0 ≤ o) (hF : ∀ j k, n + j + k ≤ q → F j k ≤ F' j k) (hi : i + n ≤ q) : coeff i (g2 a h F * ex o) ≤ coeff i (lo q n (g2 a h F') * ex o) :=
  mul_le_cm (fun s hs => by
    rw [lo, coeff_mk, if_pos (by omega), g2, coeff_mk, g2, coeff_mk]
    refine sum_le_sum fun j hj => div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hF _ _ ?_) (by positivity)) (by positivity)
    have := mem_range.mp hj; omega) fun s _ => ex_nn o0 s
/-- One packed row of `gM` or `gU`. -/
theorem lo_pp {q n e a h : ℕ} {F : ℕ → ℕ → ℚ} {f : ℕ → ℕ → ℕ} {l : ℕ → ℕ} (hF : ∀ j k, n + j + k ≤ q → 0 ≤ F j k ∧ F j k * 2 ^ e = (f j k : ℕ))
    (hl : ∀ s ≤ q, l s = cond (Nat.ble (n +. s) q) (an (fun j => get 0 (get [] (w2 q a h) j) (s -. j) *. f j (s -. j)) (List.range (Nat.succ s)) 0) 0) (hb : ∀ s ≤ q, l s ≤ 2 ^ 200) :
    PP B9 q (2 ^ 200) (2 ^ (56 + e)) (pk B9 (tab (Nat.succ q) l)) (lo q n (g2 (a / 16) (h / 16) F)) := by
  refine PP.tab fun s hs => ⟨hb s hs, ?_⟩
  rw [hl s hs, lo, coeff_mk, P512G.cond_ble]
  nrm
  split_ifs with c
  · rw [P512G.an_eq, zero_add, sumR, g2, coeff_mk]
    have sj : ∀ j ∈ range (s + 1), j ≤ s := fun j hj => Nat.lt_succ_iff.mp (mem_range.mp hj)
    refine ⟨sum_nonneg fun j hj => div_nonneg (mul_nonneg (by positivity) (hF _ _ (by have := sj j hj; omega)).1) (by positivity), ?_⟩
    rw [sum_mul, Nat.cast_sum]
    refine sum_le_sum fun j hj => ?_
    have hj := sj j hj
    rw [Nat.cast_mul, ← (hF j (s - j) (by omega)).2]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (w2_ge (a := a) (h := h) (show j + (s - j) ≤ q by omega)) (mul_nonneg (hF j (s - j) (by omega)).1 (by positivity)))
    rw [pow_add]; ring
  · simp
theorem mP_ok {q go a h o e : ℕ} {A : List ℕ} {L : ℕ → ℕ → ℚ} {M : P512K.T3} {M' : Tab} (hq : q ≤ 28) (g0 : 0 < go) (hA : Ser A L) (hM : ∀ a b h, a + b + h ≤ q → M' a b h ≤ tabQ M e a b h) (hb : bd2 (2 ^ 200) (tab (Nat.succ q) fun x => gM q (w2 q a h) M x) = true) (he : bd (2 ^ 100) (eL q o 16) = true) :
    bin1 q (dB q (go * 2) L fun x R => tri R ((a : ℚ) / (32 * go)) ((h : ℚ) / (32 * go)) ((o : ℚ) / (32 * go)) (M' x)) * 2 ^ (168 + e) ≤ Un q go * mP q (w9 *. Nat.succ q) (pk B9 (eL q o 16)) A (tab (Nat.succ q) fun x => gM q (w2 q a h) M x) := by
  rw [dB_ps fun x R _ => tri_go g0 (a : ℚ) h o (M' x) R, ← mul_assoc, mul_assoc _ _ (2 ^ _ : ℚ)]
  refine mul_le_mul_of_nonneg_left ?_ (Un_pos q g0).le
  have ep := eL_pp (B := B9) (γ := (o : ℚ) / 16) (by norm_num) (by norm_num) he
  have p1 := psum (q := q) (k := q) (m := 2 ^ 285) (n := 2 ^ 290) (s := 2 ^ 56 * 2 ^ (56 + e)) (f := fun x => mT (w9 *. Nat.succ q) (get 0 A x) (pk B9 (get [] (tab (Nat.succ q) fun x => gM q (w2 q a h) M x) x)))
    (p := fun x => aS L x * lo q x (g2 ((a : ℚ) / 16) (h / 16) (tabQ M e x))) (fun x hx => by
      have g : get [] (tab (Nat.succ q) fun x => gM q (w2 q a h) M x) x = gM q (w2 q a h) M x := get_tab _ _ (Nat.lt_succ_of_le hx)
      rw [g]
      refine pmulL hq (hA x (by omega)) (lo_pp (e := e) (f := fun j k => rd3 M x j k) (fun j k _ => ⟨tq_nn M e x j k, by rw [tabQ_rd]; exact div_mul_cancel₀ _ (by positivity)⟩) (fun s _ => rfl) fun s hs => ?_) (by positivity) (by rw [B9e]; norm_num) (by norm_num) (by rw [B9e]; norm_num)
      have b := bd2_ok hb x s
      rw [g] at b; unfold gM at b; rwa [get_tab _ _ (Nat.lt_succ_of_le hs)] at b) hq (by norm_num)
  have p2 := (pmul (n := 2 ^ 395) hq p1 ep (by positivity) (by norm_num) (by rw [B9e]; norm_num)).top (by rw [B9e]; norm_num)
  unfold mP; rw [tp_eq]
  refine le_trans ?_ p2
  rw [show (2 : ℚ) ^ (168 + e) = 2 ^ 56 * 2 ^ (56 + e) * 2 ^ 56 by rw [pow_add, pow_add]; ring]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  rw [sum_mul, map_sum, map_sum]
  refine sum_le_sum fun x hx => ?_
  have hx := mem_range.mp hx
  rw [mul_assoc]
  exact low_le (fun i hi => hA.nn (by omega) (by omega)) (aS_low L x) fun i hi => g2_lo (by positivity) (by positivity) (by positivity) (fun j k hj => hM x j k hj) hi
theorem uP_ok {q go a h o e : ℕ} {A : List ℕ} {L : ℕ → ℕ → ℚ} {U : List P512K.T3} {U' : Tb4} (hq : q ≤ 28) (g0 : 0 < go) (hA : Ser A L) (hU : ∀ a a' c H, a + a' + c + H ≤ q → U' a a' c H ≤ uQ U e a a' c H)
    (hb : bd3 (2 ^ 200) (tab (Nat.succ q) fun x => tab (Nat.succ (q -. x)) fun z => gU q (w2 q a h) U x z) = true) (he : bd (2 ^ 100) (eL q o 16) = true) :
    bin2 q (pB q (go * 2) L fun x z R => tri R ((a : ℚ) / (32 * go)) ((h : ℚ) / (32 * go)) ((o : ℚ) / (32 * go)) (U' x z)) * 2 ^ (224 + e) ≤ Un q go * uP q (w9 *. Nat.succ q) (pk B9 (eL q o 16)) A (tab (Nat.succ q) fun x => tab (Nat.succ (q -. x)) fun z => gU q (w2 q a h) U x z) := by
  rw [pB_ps fun x z R _ => tri_go g0 (a : ℚ) h o (U' x z) R, ← mul_assoc, mul_assoc _ _ (2 ^ _ : ℚ)]
  refine mul_le_mul_of_nonneg_left ?_ (Un_pos q g0).le
  have ep := eL_pp (B := B9) (γ := (o : ℚ) / 16) (by norm_num) (by norm_num) he
  have p1 := psum (q := q) (k := q) (m := 2 ^ 380) (n := 2 ^ 385) (s := 2 ^ 56 * 2 ^ 56 * 2 ^ (56 + e)) (f := fun x => an (fun z => mT (w9 *. Nat.succ q) (mT (w9 *. Nat.succ q) (get 0 A x) (get 0 A z)) (pk B9 (get [] (get [] (tab (Nat.succ q) fun x => tab (Nat.succ (q -. x)) fun z => gU q (w2 q a h) U x z) x) z))) (List.range (Nat.succ (q -. x))) 0)
    (p := fun x => ∑ z ∈ range (q - x + 1), aS L x * aS L z * lo q (x + z) (g2 ((a : ℚ) / 16) (h / 16) (uQ U e x z))) (fun x hx => by
      refine psum (k := q - x) (m := 2 ^ 375) (fun z hz => ?_) (by omega) (by norm_num)
      have g : get [] (get [] (tab (Nat.succ q) fun x => tab (Nat.succ (q -. x)) fun z => gU q (w2 q a h) U x z) x) z = gU q (w2 q a h) U x z := by rw [get_tab _ _ (Nat.lt_succ_of_le hx)]; exact get_tab _ _ (Nat.lt_succ_of_le hz)
      rw [g]
      have aa : PP B9 q (2 ^ 165) (2 ^ 56 * 2 ^ 56) (mT (w9 *. Nat.succ q) (get 0 A x) (get 0 A z)) (aS L x * aS L z) := by
        have := pmulL (n := 2 ^ 165) hq (hA x (by omega)) (pcut hq (hA z (by omega)) (by rw [B9e]; norm_num)) (by positivity) (by rw [B9e]; norm_num) (by norm_num) (by rw [B9e]; norm_num)
        rwa [mT_eq, Nat.mul_mod_mod, ← mT_eq] at this
      refine pmul hq aa (lo_pp (e := e) (f := fun j k => get 0 (get [] (get [] (get [] U (min x 8)) (min z 8)) (x + z + j - min x 8 - min z 8)) k) (fun j k _ => ⟨by unfold uQ; positivity, div_mul_cancel₀ _ (by positivity)⟩) (fun s _ => ?_) fun s hs => ?_) (by positivity) (by norm_num) (by rw [B9e]; norm_num)
      · simp only [mn_eq]; rfl
      · have b := bd3_ok hb x z s
        unfold g3 at b; rw [g] at b; unfold gU at b; rw [fN_eq, fN_eq] at b; dsimp only at b; rwa [get_tab _ _ (Nat.lt_succ_of_le hs)] at b) hq (by norm_num)
  have p2 := (pmul (n := 2 ^ 490) hq p1 ep (by positivity) (by norm_num) (by rw [B9e]; norm_num)).top (by rw [B9e]; norm_num)
  unfold uP; rw [tp_eq]
  refine le_trans ?_ p2
  rw [show (2 : ℚ) ^ (224 + e) = 2 ^ 56 * 2 ^ 56 * 2 ^ (56 + e) * 2 ^ 56 by rw [pow_add, pow_add]; ring]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  rw [pS_cut, sum_mul, map_sum, map_sum]
  refine sum_le_sum fun x hx => ?_
  have hx := mem_range.mp hx
  rw [sum_mul, map_sum, map_sum]
  refine sum_le_sum fun z hz => ?_
  have hz := mem_range.mp hz
  rw [← mul_assoc, mul_assoc (aS L x * aS L z)]
  exact low_le (mul_nn (fun i hi => hA.nn (by omega) (by omega)) fun i hi => hA.nn (by omega) (by omega)) (aa_low L x z) fun i hi => g2_lo (by positivity) (by positivity) (by positivity) (fun j k hj => hU x z j k hj) hi
end P512Z
