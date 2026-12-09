import ShrincsGolfCandidate.S2795.PairKRb
/-! # The steps of round 1 are right: output tables, and `Num1` (`PairKRc.lean`) -/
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
theorem m14 (V : ℕ → Tb4) (hq : q ≤ 28) (hL : LcOk L) (h : StOk q S L c) {T : T2} {K : Tb4} (hT : Rw2 (14 * 2 ^ 64) T K) {a b H : ℕ} (hs : a + b + H ≤ q) :
    sT (a + b) (K a b) (fun x z => d1V (k1Q PD0.KT) (mkD S c V).W (mkD S c V).G [F1 S, F2 S] ((mkD S c V).u S) (a + b) x z H (q - (a + b) - H)) ≤ (d14 T c.d (min a 8) (a + b - min a 8) H : ℚ) / 2 ^ (eDq S + 40) := by
  obtain ⟨_, _, hf⟩ := hT a b (by omega)
  exact (sT_mono (fun x z hx => (hf x z hx).2.1) fun x z hx => d1_ok hq hL.k1 h.dk rfl rfl hx hs).trans (d14_ok hq h.dk hT le_rfl hs)
/-- One target. -/
theorem stM_ok (V : ℕ → Tb4) (hq : q ≤ 28) (hL : LcOk L) (h : StOk q S L c) {e κ : ℕ} {X b M : P512K.T3} {R : T2} {K : Tb3} (hM : stM q S e κ c.DT b R M = true) (hR : Rw1 R K) (hV : bd3 (2 ^ 64) X = true) (hb : stB 272 1 14 16 q X b = true) {a b' H : ℕ} (hs : a + b' + H ≤ q) :
    ∑ x ∈ range (a + b' + 1), K a b' x * b16 (14 / 16) (tabQ X e) x H (q - a - b' - H) + (mkD S c V).m S (fun x z => ∑ e ∈ E14, Lr.T e a b' x z) (Lr.T8 a b') (a + b') H (q - a - b' - H) ≤ tabQ M (e + 40) a b' H := by
  have t := h.t
  have pB : 2 ^ 64 * 8 ^ 28 * 16 ^ 28 < 2 ^ 272 := by norm_num
  have d1 := dr_ok (γ := 14 / 16) (e := e) hq hR (by norm_num) (fun x H O hx => stB_ok hb hV hq (by norm_num) (by norm_num) (by norm_num) (by norm_num) pB hx) hs
  have d2 := g2' (m14 V hq hL h hL.t hs) (k8v_ok hq t hL.t8 hs)
  rw [← t.dt hs] at d2
  unfold stM at hM
  rw [fN_eq, fLL_eq, fL3_eq] at hM
  have g := ckG_ok (cnd hM).1 hs
  rw [t3b_rd _ hs] at g
  rw [cm', dm_eq, tabQ_rd]
  refine le_trans ?_ (dv2 _ ((Nat.cast_le (α := ℚ)).mpr g))
  rw [add_assoc (sT _ _ _), add_comm]
  refine (add_le_add (d2.trans (rs_ok _ _ e)) d1).trans (le_of_eq ?_)
  rw [rd3, mn_eq, ← add_div, ← Nat.cast_add]; rfl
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
/-- **Round 1 at one load.** The five forms come from `PairKVe.lean`. -/
theorem num1_ok {V : ℕ → Tb4} (hq : q ≤ 28) (hL : LcOk L) (h : StOk q S L c) (e1 : ckS q S.n1.E = true) (e2 : ckS q S.n2.E = true) (hf : ∀ e, ∀ f ∈ (mkD S c V).X.fs e, f.Ok q)
    (v0 : ∀ a b a' b', a + b + a' + b' ≤ q → mg2 Lr.K0 (E2 S) a b a' b' ≤ V 0 a b a' b') (v1 : ∀ a b a' b', a + b + a' + b' ≤ q → mg2 Lr.B0 (G1 S).E a b a' b' ≤ V 1 a b a' b')
    (v2 : ∀ a b a' b', a + b + a' + b' ≤ q → mg2 Lr.B1 (G2 S).E a b a' b' ≤ V 2 a b a' b') (v3 : ∀ a b a' b', a + b + a' + b' ≤ q → 2 * mg2 Lr.F0 (G1 S).E a b a' b' ≤ V 3 a b a' b')
    (v4 : ∀ a b a' b', a + b + a' + b' ≤ q → 2 * mg2 Lr.F1 (G2 S).E a b a' b' ≤ V 4 a b a' b') : Num1 q S Lr (mkD S c V) := by
  obtain ⟨⟨b1, b2, b3, b4, b5⟩, ⟨g1, g2, g3', g4, g5⟩, m1, m2, m3, y1, k1, k2, k3, k4, k5⟩ := h.a
  have pB : 2 ^ 64 * 8 ^ 28 * 16 ^ 28 < 2 ^ 272 := by norm_num
  have pD : 2 ^ 64 * 8 ^ 28 * 16794 ^ 28 < 2 ^ 544 := by norm_num
  have pH := stP_ok (e := S.eY) (γ := 14 / 16) hq h.H hL.kH (by norm_num) fun x H O hx => stB_ok h.bH b5 hq (by norm_num) (by norm_num) (by norm_num) (by norm_num) pB hx
  have pD := stP_ok (e := S.eY) (γ := (12 + 2 * (1229 / 1024)) / 16) hq h.D hL.kD (by norm_num) fun x H O hx => stB_ok h.bD b5 hq (by norm_num) (by norm_num) (by norm_num) (by norm_num) pD hx
  have mO : ckH q 1382 c.o.MO = true := by have := h.O; unfold stM at this; rw [fN_eq, fLL_eq, fL3_eq] at this; exact (cnd this).2
  have mT : ckH q 1434 c.o.MT = true := by have := h.M; unfold stM at this; rw [fN_eq, fLL_eq, fL3_eq] at this; exact (cnd this).2
  have t := h.t
  refine { rW := ckG_q g1 _, rG := ckG_q g2 _, rV := ckG_q g3' _, rO := ckG_q g4 _, rY := ckG_q g5 _, yW := ckM_ok m1 _, yG := ckM_ok m2 _, cW := ckH_ok k1 (by norm_num) (by norm_num) _, cG := ckH_ok k2 (by norm_num) (by norm_num) _, cV := ckH_ok k3 (by norm_num) (by norm_num) _, cO := ckH_ok k4 (by norm_num) (by norm_num) _, yb := ckB_ok m3 y1 (by norm_num) (by norm_num) _, yh := ckH_ok k5 (by norm_num) (by norm_num) _, u1 := fU_ok _ _, u2 := fU_ok _ _, w := wR_ok hq _ hL.s, w8 := wR_ok hq _ hL.s8, ok := ?_, pH := pH.1, pD := pD.1, dO := fun a b H hs => stM_ok V hq hL h h.O hL.kO b4 h.bO hs, dV := fun a b H hs => stM_ok V hq hL h h.M hL.kV b3 h.bX hs, dU := ?_, v0 := v0, v1 := v1, v2 := v2, v3 := v3, v4 := v4 }
  · refine { o := ckH_ok mO (by norm_num [Dt1.X]) (by norm_num) _, m := ckH_ok mT (by norm_num [Dt1.X]) (by norm_num) _, u0 := fun a a' d H _ => ?_, uc := fun a a' d H hs => ?_, ku := by norm_num [Dt1.X], f := hf, b := fun e => ?_, h := fun e => ?_ }
    · change 0 ≤ P512Z.uQ c.o.U (S.eV + 40) a a' d H; unfold P512Z.uQ; positivity
    · obtain ⟨u, hu, h1, -⟩ := stU_ok h.U (show a + a' + d + H ≤ q by omega)
      change P512Z.uQ c.o.U (S.eV + 40) a a' d (H + 1) ≤ 1229 / 1024 * P512Z.uQ c.o.U (S.eV + 40) a a' d H
      rw [hu, hu]; exact k_up (by norm_num) _ h1
    · unfold R1T.P; split_ifs; exacts [pH.2.1, pD.2.1]
    · unfold R1T.P; split_ifs; exacts [pH.2.2.1, pD.2.2.1]
  · intro a a' d H hs
    obtain ⟨u, hu, -, h1⟩ := stU_ok h.U hs
    change _ ≤ P512Z.uQ c.o.U (S.eV + 40) a a' d H
    rw [hu, dm_eq]
    refine le_trans ?_ (dv2 _ ((Nat.cast_le (α := ℚ)).mpr h1))
    have q1 : a + (a' + d) = a + a' + d := by ring
    have q2 : a' + (a + d) = a + a' + d := by ring
    -- own rows
    obtain ⟨f, r, hf⟩ := hL.j a a' d (by omega)
    have j1 : ∑ x ∈ range (a + a' + d + 1), Lr.J a a' d x * b16 (14 / 16) (tabQ c.VX S.eV) x H (q - (a + a' + d) - H) ≤
        ((dt 144 (a + a' + d) (get 0 (get [] (get [] L.J (min a 8)) (min a' 8)) (a + a' + d - min a 8 - min a' 8)) (get 0 (get [] (rb q c.bX) (a + a' + d)) H) : ℕ) : ℚ) / 2 ^ (S.eV + 40) := by
      have hb : ∀ x H O, x + O + H ≤ q → b16 (14 / 16) (tabQ c.VX S.eV) x H O ≤ (g3 c.bX x O H : ℚ) / 2 ^ S.eV ∧ g3 c.bX x O H ≤ 2 ^ 74 := fun x H O hx => stB_ok h.bX b3 hq (by norm_num) (by norm_num) (by norm_num) (by norm_num) pB hx
      have v : dt 144 (a + a' + d) (get 0 (get [] (get [] L.J (min a 8)) (min a' 8)) (a + a' + d - min a 8 - min a' 8)) (get 0 (get [] (rb q c.bX) (a + a' + d)) H) = ∑ x ∈ range (a + a' + d + 1), f x * g3 c.bX x (q - (a + a' + d) - H) H := by
        unfold rb sH
        nrm
        rw [r, get_tab _ _ (by omega), get_tab _ _ (by omega)]
        exact dt_tab B7e (fun x hx => (hf x hx).1) (fun x hx => (hb x H (q - (a + a' + d) - H) (by omega)).2) (by rw [B7e]; calc (a + a' + d + 1) * (2 ^ 64 * 2 ^ 74) ≤ 29 * (2 ^ 64 * 2 ^ 74) := by gcongr; omega
                                                                                                                              _ < 2 ^ 144 := by norm_num)
      rw [v, Nat.cast_sum, sum_div]
      refine sum_le_sum fun x hx => ?_
      have hx := Nat.lt_succ_iff.mp (mem_range.mp hx)
      obtain ⟨-, k0, k1⟩ := hf x hx
      have k1 : Lr.J a a' d x ≤ f x / 2 ^ 40 := by rwa [le_div_iff₀ (by positivity)]
      refine (mul_le_mul k1 (hb x H _ (by omega)).1 (b16_nn (by norm_num) _ _ _ _ _) (by positivity)).trans (le_of_eq ?_)
      push_cast; rw [pow_add]; field_simp
    -- far leaves
    have w0 : ∀ {T : P512K.T3} {m : ℕ} {R : T2} {K : Tb4}, Rw2 m R K → ∀ x z, x + z ≤ a + a' + d → 0 ≤ wR T K a a' d x z := fun hR x z hx => (wR_ok hq _ hR a a' d x z (by omega) hx).1
    have f1 := d14_ok hq h.dk hL.s le_rfl (show a + (a' + d) + H ≤ q by omega)
    have f2 := d14_ok hq h.dk hL.s le_rfl (show a' + (a + d) + H ≤ q by omega)
    rw [← t.ds (by omega), q1] at f1
    rw [← t.ds (by omega), q2] at f2
    have j2 : sT (a + a' + d) (wR c.DS (fun a b x z => ∑ e ∈ E14, Lr.S e a b x z) a a' d) (fun x z => d1V (k1Q PD0.KT) (mkD S c V).W (mkD S c V).G [F1 S, F2 S] ((mkD S c V).u S) (a + a' + d) x z H (q - (a + a' + d) - H)) ≤
        (hm (rd3 c.DS a (a' + d) 0) (rd3 c.DS a' (a + d) 0) (rd3 c.DS a (a' + d) H) (rd3 c.DS a' (a + d) H) (eDq S) S.eV : ℚ) / 2 ^ (S.eV + 40) := by
      refine (sT_mono (w0 hL.s) fun x z hx => d1_ok hq hL.k1 h.dk rfl rfl hx (by omega)).trans ?_
      refine le_trans (le_of_eq (sT_mix fun x z hx => by rw [dv_sym h.dk (by omega) hx])) (le_trans ?_ (hm_ok _ _ _ _ _ _))
      have t0 := th_pos c.DS a a' d
      exact div_le_div_of_nonneg_right (add_le_add (mul_le_mul_of_nonneg_left f1 t0.le) (mul_le_mul_of_nonneg_left f2 (inv_pos.mpr t0).le)) (by norm_num)
    -- the leaf `l + 8`
    have f1 := k8v_ok hq t hL.s8 (show a + (a' + d) + H ≤ q by omega)
    have f2 := k8v_ok hq t hL.s8 (show a' + (a + d) + H ≤ q by omega)
    rw [← t.d8 (by omega), q1] at f1
    rw [← t.d8 (by omega), q2] at f2
    have j3 : sT (a + a' + d) (wR c.D8 Lr.S8 a a' d) (fun x z => m81 (G1 S) x z H (q - (a + a' + d) - H)) + sT (a + a' + d) (wR c.D8 Lr.S8 a a' d) (fun x z => m81 (G2 S) x z H (q - (a + a' + d) - H)) ≤
        (hm (rd3 c.D8 a (a' + d) 0) (rd3 c.D8 a' (a + d) 0) (rd3 c.D8 a (a' + d) H) (rd3 c.D8 a' (a + d) H) (eDq S) S.eV : ℚ) / 2 ^ (S.eV + 40) := by
      refine le_trans (le_of_eq (congrArg₂ (· + ·) (sT_mix fun x z hx => m81_sym e1 _ _ _ (by omega)) (sT_mix fun x z hx => m81_sym e2 _ _ _ (by omega)))) (le_trans ?_ (show (th c.D8 a a' d * _ + (th c.D8 a a' d)⁻¹ * _) / 2 ≤ _ from hm_ok _ _ _ _ _ _))
      have t0 := th_pos c.D8 a a' d
      refine le_trans (le_of_eq ?_) (div_le_div_of_nonneg_right (add_le_add (mul_le_mul_of_nonneg_left f1 t0.le) (mul_le_mul_of_nonneg_left f2 (inv_pos.mpr t0).le)) (by norm_num))
      ring
    rw [add_assoc (sT _ _ _), ← add_assoc]
    exact g2' (g2' j1 j2) j3
end
end P512K
