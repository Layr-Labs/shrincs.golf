import ShrincsGolfCandidate.S2795.PathKin
/-! # The law programs of rounds 0 and 1 for the real codes (`PathLw.lean`) -/
set_option exponentiation.threshold 100000
set_option maxRecDepth 100000
namespace P512E
set_option linter.unusedSectionVars false
open Finset
open ShrincsGolfCandidate.M167_2832.SplitFast (force force_eq force1 force1_eq force2 force2_eq nth mp mp_eq)
open P512 (ones)
open P512S (rl at3)

/-- Score of a round with `N` words, from its covered share. -/
noncomputable def scE (N : ℕ) (x : ℚ) : ℕ := min 15 (sN N ⌊x * N⌋₊)
theorem scE_top (N : ℕ) (x : ℚ) : scE N x ≤ 15 := min_le_left _ _
theorem sN1 : ∀ T : Fin 168, sN 167 T.val ≤ 15 := by decide +kernel
theorem sN0 : ∀ T : Fin 174, sN 173 T.val ≤ 15 := by decide +kernel
theorem scE_ok {N : ℕ} (hN : 0 < N) (h : ∀ T : Fin (N + 1), sN N T.val ≤ 15) (T : ℕ) (_ : 1 ≤ T) (hT : T ≤ N) : scE N ((T : ℚ) / N) = sN N T := by
  have : (N : ℚ) ≠ 0 := by positivity
  unfold scE; rw [div_mul_cancel₀ _ this, Nat.floor_natCast, min_eq_right (h ⟨T, by omega⟩)]

/-- Numbers of rounds 1 and 0. -/
noncomputable def nm1 (m W q : ℕ) : ℕ → ℕ → ℕ → ℕ := nmE W 1 14 (O1 m W 0) (O1 m W 1) fun n S => nth 0 (nth [] (frG (bsL 1 14 (2 ^ (W * 16))) CP1 CN1 q) n) S
noncomputable def nm0 (m W q : ℕ) : ℕ → ℕ → ℕ → ℕ := nmE W 3 12 (O0 m W 0) (O0 m W 1) fun n S => nth 0 (nth [] (frG (bsL 3 12 (2 ^ (W * 16))) CP0 CN0 q) n) S
theorem nm1_ok (m W q : ℕ) : NmOK dg1 ![6, 7, 7, 4] 167 m 8 W q (nm1 m W q) where
  cap := code1.cap
  card := card1
  zero s := by unfold nm1 nmE; rw [if_pos (by norm_num), if_pos rfl]
  cnt M l _ _ _ hs hq hM ha hx h0 := nm_cnt code1 mo8 lev8.2.1 lev8.2.2 (fun Q => (nER Q).1) cf1 (fun v w S h h' => own1 m W h h') M l hs hq hM ha hx h0
  cn8 l _ _ hs hx := nm_cn8 mo8 lev8.2.1 lev8.2.2 W _ _ _ l hs hx
theorem nm0_ok (m W q : ℕ) : NmOK dg0 ![4, 6, 8, 8] 173 m 4 W q (nm0 m W q) where
  cap := code0.cap
  card := card0
  zero s := by unfold nm0 nmE; rw [if_pos (by norm_num), if_pos rfl]
  cnt M l _ _ _ hs hq hM ha hx h0 := nm_cnt code0 mo4 lev4.2.1 lev4.2.2 (fun Q => (nER Q).2) cf0 (fun v w S h h' => own0 m W h h') M l hs hq hM ha hx h0
  cn8 l _ _ hs hx := nm_cn8 mo4 lev4.2.1 lev4.2.2 W _ _ _ l hs hx

/-- Widths of the two moments. -/
structure WOK (m W Pw q : ℕ) : Prop where
  m1 : 1 ≤ m
  q28 : q ≤ 28
  pw : 34 ≤ Pw
  n1 : 167 ^ (m + 7) ≤ 2 ^ (Pw - 2)
  n0 : 173 ^ (m + 7) ≤ 2 ^ (Pw - 2)
  w1 : 16 ^ q * 167 ^ (m + 7) < 2 ^ W
  w0 : 16 ^ q * 173 ^ (m + 7) < 2 ^ W
  wd : 4 * q + 33 + (Pw - 32 + q) < W
theorem wA {q : ℕ} (hq : q ≤ 28) : WOK 1 288 146 q :=
  ⟨le_rfl, hq, by norm_num, by norm_num, by norm_num, lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hq)) (by norm_num),
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hq)) (by norm_num), by omega⟩
theorem wB {q : ℕ} (hq : q ≤ 28) : WOK 2 313 171 q :=
  ⟨by norm_num, hq, by norm_num, by norm_num, by norm_num, lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hq)) (by norm_num),
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hq)) (by norm_num), by omega⟩

/-- **Round 1**: table, shape and law. -/
theorem lw1_ok {m W Pw q : ℕ} (h : WOK m W Pw q) : ∃ K w, (∀ k, lw1 m W Pw q (O1 m W 0) (O1 m W 1) k = k K) ∧ KOK W q (fun s => min s 8 + 1) K w ∧
    ∀ {Z : Type} [Fintype Z] [DecidableEq Z] (M : Finset Z) (l : L16), ∀ s ≤ q, Fintype.card Z = s → ∀ x e, x + e ≤ s → ∀ d, lwU dg1 m (scE 167) 8 M l x e d * (16 ^ s * 2 ^ 32) ≤ (w s (min M.card 8) x e d : ℕ) := by
  have a := kin1_ok (Pw := Pw) (nm1_ok m W q) h.m1 (scE_ok (by norm_num) sN1) (scE_top 167) h.n1 h.pw h.q28 h.w1 (by have := h.wd; omega)
  refine ⟨_, _, fun k => ?_, a.1, a.2⟩
  unfold lw1 cst
  rw [lawE_eq (OWT_sh _ _ _ _ _ _ _ _ _ _ _ _) (OWT_sh _ _ _ _ _ _ _ _ _ _ _ _)]
  simp only [force_eq, force4_eq]
  rfl
/-- **Round 0**. -/
theorem lw0_ok {m W Pw q : ℕ} (h : WOK m W Pw q) : ∃ K w, (∀ k, lw0 m W Pw q (O0 m W 0) (O0 m W 1) k = k K) ∧ KOK W q (fun _ => 2) K w ∧
    ∀ {g : ℕ} (e0 : Fin g) (Z : Type) [Fintype Z] [DecidableEq Z] (l : L16), g = 1 ∨ g = 2 → ∀ s ≤ q, Fintype.card Z = s → ∀ x e, x + e ≤ s → ∀ d, lwG dg0 m (scE 173) 4 e0 Z l x e d * (16 ^ s * 2 ^ 32) ≤ (w s (g - 1) x e d : ℕ) := by
  have a := kin0_ok (Pw := Pw) (nm0_ok m W q) h.m1 (scE_ok (by norm_num) sN0) (scE_top 173) h.n0 h.pw h.q28 h.w0 h.wd
  refine ⟨_, _, fun k => ?_, a.1, a.2⟩
  unfold lw0 cst
  rw [lawE_eq (OWT_sh _ _ _ _ _ _ _ _ _ _ _ _) (OWT_sh _ _ _ _ _ _ _ _ _ _ _ _)]
  simp only [force_eq, force4_eq]
  rfl

/-! ### Weighted round-0 and round-1 laws (`N = 512`) -/
theorem sN512 : ∀ T : Fin 513, sN 512 T.val ≤ 15 := fun _ => by unfold sN; simp only [Nat.sub_eq]; omega
noncomputable def nm1W (m W q : ℕ) : ℕ → ℕ → ℕ → ℕ := nmE W 1 14 (O1W m W 0) (O1W m W 1) fun n S => nth 0 (nth [] (frG (bsL 1 14 (2 ^ (W * 16))) CP1 CN1 q) n) S
noncomputable def nm0W (m W q : ℕ) : ℕ → ℕ → ℕ → ℕ := nmE W 3 12 (O0W m W 0) (O0W m W 1) fun n S => nth 0 (nth [] (frG (bsL 3 12 (2 ^ (W * 16))) CP0 CN0 q) n) S
theorem nm1W_ok (m W q : ℕ) : NmOK dg1W ![6, 7, 7, 4] 512 m 8 W q (nm1W m W q) where
  cap := code1W.cap
  card := card1W
  zero s := by unfold nm1W nmE; rw [if_pos (by norm_num), if_pos rfl]
  cnt M l _ _ _ hs hq hM ha hx h0 := nm_cntW code1W mo8 lev8.2.1 lev8.2.2 (fun Q => (nER Q).1) cf1 (fun v w S h h' => own1W m W h h') M l hs hq hM ha hx h0
  cn8 l _ _ hs hx := nm_cn8 mo8 lev8.2.1 lev8.2.2 W _ _ _ l hs hx
theorem nm0W_ok (m W q : ℕ) : NmOK dg0W ![4, 6, 8, 8] 512 m 4 W q (nm0W m W q) where
  cap := code0W.cap
  card := card0W
  zero s := by unfold nm0W nmE; rw [if_pos (by norm_num), if_pos rfl]
  cnt M l _ _ _ hs hq hM ha hx h0 := nm_cntW code0W mo4 lev4.2.1 lev4.2.2 (fun Q => (nER Q).2) cf0 (fun v w S h h' => own0W m W h h') M l hs hq hM ha hx h0
  cn8 l _ _ hs hx := nm_cn8 mo4 lev4.2.1 lev4.2.2 W _ _ _ l hs hx

structure WOKW (m W Pw q : ℕ) : Prop where
  m1 : 1 ≤ m
  q28 : q ≤ 28
  pw : 34 ≤ Pw
  n1 : 512 ^ (m + 7) ≤ 2 ^ (Pw - 2)
  n0 : 512 ^ (m + 7) ≤ 2 ^ (Pw - 2)
  w1 : 16 ^ q * 512 ^ (m + 7) < 2 ^ W
  w0 : 16 ^ q * 512 ^ (m + 7) < 2 ^ W
  wd : 4 * q + 33 + (Pw - 32 + q) < W
theorem wAW {q : ℕ} (hq : q ≤ 28) : WOKW 1 288 146 q :=
  ⟨le_rfl, hq, by norm_num, by norm_num, by norm_num, lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hq)) (by norm_num),
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hq)) (by norm_num), by omega⟩
theorem wBW {q : ℕ} (hq : q ≤ 28) : WOKW 2 313 171 q :=
  ⟨by norm_num, hq, by norm_num, by norm_num, by norm_num, lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hq)) (by norm_num),
    lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hq)) (by norm_num), by omega⟩

theorem lw1W_ok {m W Pw q : ℕ} (h : WOKW m W Pw q) : ∃ K w, (∀ k, lw1W m W Pw q (O1W m W 0) (O1W m W 1) k = k K) ∧ KOK W q (fun s => min s 8 + 1) K w ∧
    ∀ {Z : Type} [Fintype Z] [DecidableEq Z] (M : Finset Z) (l : L16), ∀ s ≤ q, Fintype.card Z = s → ∀ x e, x + e ≤ s → ∀ d, lwU dg1W m (scE 512) 8 M l x e d * (16 ^ s * 2 ^ 32) ≤ (w s (min M.card 8) x e d : ℕ) := by
  have a := kin1_ok (Pw := Pw) (nm1W_ok m W q) h.m1 (scE_ok (by norm_num) sN512) (scE_top 512) h.n1 h.pw h.q28 h.w1 (by have := h.wd; omega)
  refine ⟨_, _, fun k => ?_, a.1, a.2⟩
  unfold lw1W cst
  rw [lawE_eq (OWTW_sh _ _ _ _ _ _ _ _ _ _ _ _ _) (OWTW_sh _ _ _ _ _ _ _ _ _ _ _ _ _)]
  simp only [force_eq, force4_eq]
  rfl
theorem lw0W_ok {m W Pw q : ℕ} (h : WOKW m W Pw q) : ∃ K w, (∀ k, lw0W m W Pw q (O0W m W 0) (O0W m W 1) k = k K) ∧ KOK W q (fun _ => 2) K w ∧
    ∀ {g : ℕ} (e0 : Fin g) (Z : Type) [Fintype Z] [DecidableEq Z] (l : L16), g = 1 ∨ g = 2 → ∀ s ≤ q, Fintype.card Z = s → ∀ x e, x + e ≤ s → ∀ d, lwG dg0W m (scE 512) 4 e0 Z l x e d * (16 ^ s * 2 ^ 32) ≤ (w s (g - 1) x e d : ℕ) := by
  have a := kin0_ok (Pw := Pw) (nm0W_ok m W q) h.m1 (scE_ok (by norm_num) sN512) (scE_top 512) h.n0 h.pw h.q28 h.w0 h.wd
  refine ⟨_, _, fun k => ?_, a.1, a.2⟩
  unfold lw0W cst
  rw [lawE_eq (OWTW_sh _ _ _ _ _ _ _ _ _ _ _ _ _) (OWTW_sh _ _ _ _ _ _ _ _ _ _ _ _ _)]
  simp only [force_eq, force4_eq]
  rfl
end P512E
