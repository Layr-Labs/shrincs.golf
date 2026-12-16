-- Modified 2026-12-16 (Yukon, S2754 link 0): kernel checking re-enabled (option line removed); otherwise matejbester PR 974 (92c84d21) unchanged.
import ShrincsGolfCandidate.S2795.PairKRb
/-! # The steps of round 1 are right: root and two-owner bounds (`PairKRc.lean`) -/
namespace P512K
open P512S Finset P512P P512V
open P512G hiding cond_ble an_eq
set_option exponentiation.threshold 100000
section
variable {q : ℕ} {S : St} {L : Lc} {c : Ck}
/-- From scale `2 ^ (e + 40)` to `2 ^ (e' + 40)`. -/
theorem rs_ok (n e e' : ℕ) : (n : ℚ) / 2 ^ (e + 40) ≤ (rs e e' n : ℚ) / 2 ^ (e' + 40) := by
  rw [le_div_iff₀ (by positivity)]
  refine cl_ge (by nrm; positivity) (le_of_eq ?_)
  nrm; push_cast; rw [pow_add, pow_add]; field_simp
theorem g2' {a b e : ℕ} {x y : ℚ} (hx : x ≤ (a : ℚ) / 2 ^ e) (hy : y ≤ (b : ℚ) / 2 ^ e) : x + y ≤ ((a + b : ℕ) : ℚ) / 2 ^ e := by rw [Nat.cast_add, add_div]; exact add_le_add hx hy
theorem cm' (a b H : ℕ) : q - a - b - H = q - (a + b) - H := by omega
/-! ### Roots -/
theorem rt_ge (v : ℕ) : v ≤ rt v * rt v := by
  unfold rt
  rw [fN_eq, fN_eq, fN_eq, fN_eq, fN_eq, fN_eq, P512G.cond_ble]
  split_ifs with h
  · exact h
  · change v ≤ (v + 1) * (v + 1); nlinarith
theorem sq_sum {e : ℕ} {γ : ℚ} {V b : P512K.T3} (hq : q ≤ 28) (g0 : 0 ≤ γ) (hb : ∀ x H O, x + O + H ≤ q → b16 γ (tabQ V e) x H O ≤ (g3 b x O H : ℚ) / 2 ^ e ∧ g3 b x O H ≤ 2 ^ 74) {a b' H : ℕ} (hs : a + b' + H ≤ q)
    {A : List (ℕ × T2)} {Ks : List (ℕ × Tb3)} (h : List.Forall₂ (fun t k => t.1 = k.1 ∧ Rw1 t.2 k.2) A Ks) :
    (Ks.map fun t => (t.1 : ℚ) * (∑ x ∈ range (a + b' + 1), t.2 a b' x * b16 γ (tabQ V e) x H (q - (a + b') - H)) ^ 2).sum ≤
      ((A.map fun t => t.1 * (dr t.2 (rb q b) (min a 8) (a + b' - min a 8) H * dr t.2 (rb q b) (min a 8) (a + b' - min a 8) H)).sum : ℕ) / (2 ^ (e + 40)) ^ 2 := by
  induction h with
  | nil => simp
  | @cons t k _ _ h _ ih =>
    obtain ⟨h1, h2⟩ := h
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, Nat.cast_add, add_div]
    refine add_le_add ?_ ih
    have d := dr_ok hq h2 g0 hb hs
    have p : 0 ≤ ∑ x ∈ range (a + b' + 1), k.2 a b' x * b16 γ (tabQ V e) x H (q - (a + b') - H) := sum_nonneg fun x hx => by
      obtain ⟨_, _, hf⟩ := h2 a b' (by omega)
      exact mul_nonneg (hf x (Nat.lt_succ_iff.mp (mem_range.mp hx))).2.1 (b16_nn g0 _ _ _ _ _)
    rw [← h1]
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ p d 2) (Nat.cast_nonneg _)).trans (le_of_eq ?_)
    push_cast; rw [div_pow]; ring
theorem stP_ok (hq : q ≤ 28) {e : ℕ} {γ : ℚ} {V b P : P512K.T3} {A : List (ℕ × T2)} {F : L16 → Tb3} (hP : stP q A b P = true) (hA : Gd Rw1 E14 F A) (g0 : 0 ≤ γ) (hb : ∀ x H O, x + O + H ≤ q → b16 γ (tabQ V e) x H O ≤ (g3 b x O H : ℚ) / 2 ^ e ∧ g3 b x O H ≤ 2 ^ 74) :
    PrOK q γ F (tabQ V e) (tabQ P e) ∧ YClo q 4 (tabQ P e) ∧ HClo q (1229 / 1024) (tabQ P e) ∧ bd3 (2 ^ 69) P = true := by
  unfold stP at hP
  rw [fLL_eq, fL3_eq] at hP
  obtain ⟨p1, hP⟩ := cnd hP; obtain ⟨p2, hP⟩ := cnd hP; obtain ⟨p3, hP⟩ := cnd hP; obtain ⟨p4, p5⟩ := cnd hP
  refine ⟨fun a b' H hs => ⟨tq_nn _ _ _ _ _, ?_⟩, ckB_ok p2 p3 (by norm_num) (by norm_num) e, ckH_ok p4 (by norm_num) (by norm_num) e, p5⟩
  obtain ⟨Ks, k1, k2⟩ := hA
  rw [cm', k1 fun K => (∑ x ∈ range (a + b' + 1), K a b' x * b16 γ (tabQ V e) x H (q - (a + b') - H)) ^ 2]
  refine (sq_sum hq g0 hb hs k2).trans ?_
  have g := ckG_ok p1 hs
  unfold pR at g
  rw [t3b_rd _ hs, fN_eq, P512G.an_eq, zero_add] at g
  set v := (A.map fun t => t.1 * (dr t.2 (rb q b) (min a 8) (a + b' - min a 8) H * dr t.2 (rb q b) (min a 8) (a + b' - min a 8) H)).sum with hv
  have g : cl (rt v) (2 ^ 40) ≤ rd3 P a b' H := g
  have c1 := (cl_le (n := rt v) (d := 2 ^ 40) (by norm_num)).trans (show (cl (rt v) (2 ^ 40) : ℚ) ≤ rd3 P a b' H by exact_mod_cast g)
  have r1 : (v : ℚ) ≤ (rt v : ℚ) ^ 2 := by rw [sq]; exact_mod_cast rt_ge v
  rw [tabQ_rd]
  have c2 : (rt v : ℚ) / 2 ^ (e + 40) ≤ rd3 P a b' H / 2 ^ e := by
    refine le_trans (le_of_eq ?_) (dv2 e c1)
    push_cast; rw [pow_add]; field_simp; norm_num
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) c2 2)
  rw [div_pow]; exact div_le_div_of_nonneg_right r1 (by positivity)
/-! ### Two owners of one group -/
theorem hm_ok (p0 r0 p r eD eV : ℕ) : ((2 ^ lg p0 r0 / 2 ^ lg r0 p0 : ℚ) * (p / 2 ^ (eD + 40)) + (2 ^ lg p0 r0 / 2 ^ lg r0 p0 : ℚ)⁻¹ * (r / 2 ^ (eD + 40))) / 2 ≤ (hm p0 r0 p r eD eV : ℚ) / 2 ^ (eV + 40) := by
  rw [le_div_iff₀ (by positivity)]
  unfold hm
  generalize lg p0 r0 = i; generalize lg r0 p0 = j
  refine cl_ge (by nrm; positivity) (le_of_eq ?_)
  nrm; push_cast
  rw [pow_add (2 : ℚ) eD, pow_add (2 : ℚ) eV, pow_add (2 : ℚ) (i + j + 1), pow_add (2 : ℚ) (i + j), pow_add (2 : ℚ) i, two_mul, two_mul, pow_add (2 : ℚ) i, pow_add (2 : ℚ) j]
  field_simp
theorem stU_ok (hU : stU q S L.J c.bX c.DS c.D8 c.o.U = true) {a a' d H : ℕ} (hs : a + a' + d + H ≤ q) :
    (∃ u, (∀ k, P512Z.uQ c.o.U (S.eV + 40) a a' d k = (get 0 u k : ℕ) / 2 ^ (S.eV + 40)) ∧ get 0 u (H + 1) * 1024 ≤ 1229 * get 0 u H ∧
      dt 144 (a + a' + d) (get 0 (get [] (get [] L.J (min a 8)) (min a' 8)) (a + a' + d - min a 8 - min a' 8)) (get 0 (get [] (rb q c.bX) (a + a' + d)) H) +
        hm (rd3 c.DS a (a' + d) 0) (rd3 c.DS a' (a + d) 0) (rd3 c.DS a (a' + d) H) (rd3 c.DS a' (a + d) H) (eDq S) S.eV + hm (rd3 c.D8 a (a' + d) 0) (rd3 c.D8 a' (a + d) 0) (rd3 c.D8 a (a' + d) H) (rd3 c.D8 a' (a + d) H) (eDq S) S.eV ≤ get 0 u H) := by
  refine ⟨get [] (get [] (get [] c.o.U (min a 8)) (min a' 8)) (a + a' + d - min a 8 - min a' 8), fun _ => rfl, ?_⟩
  unfold stU at hU
  rw [fN_eq, fN_eq, fLL_eq] at hU
  have h := al_ok hU (min a 8) (lt1 (by rw [mn_eq]; omega))
  have h := al_ok h (min a' 8) (lt1 (by rw [mn_eq]; change _ ≤ min (q - min a 8) 8; omega))
  have h := al_ok h (a + a' + d - min a 8 - min a' 8) (lt1 (show _ ≤ q - min a 8 - min a' 8 by omega))
  rw [ev_eq, ev_eq, ev_eq, ev_eq, ev_eq, fN_eq] at h
  have h := al_ok h H (lt1 (show H ≤ q - min a 8 - min a' 8 - (a + a' + d - min a 8 - min a' 8) by omega))
  obtain ⟨h1, h2⟩ := cnd h
  have h1 := Nat.le_of_ble_eq_true h1; have h2 := Nat.le_of_ble_eq_true h2
  refine ⟨h2, ?_⟩
  have e1 : min a' 8 +. (a + a' + d - min a 8 - min a' 8) = a + (a' + d) - min a 8 := by change min a' 8 + _ = _; omega
  have e2 : min a 8 +. (a + a' + d - min a 8 - min a' 8) = a' + (a + d) - min a' 8 := by change min a 8 + _ = _; omega
  have e3 : min a 8 +. min a' 8 +. (a + a' + d - min a 8 - min a' 8) = a + a' + d := by change min a 8 + min a' 8 + _ = _; omega
  rw [e1, e2, e3] at h1
  simp only [rd3_eq]
  exact h1
end
end P512K
