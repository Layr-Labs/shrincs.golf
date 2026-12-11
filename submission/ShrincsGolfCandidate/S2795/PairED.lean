import ShrincsGolfCandidate.S2795.PairEC
import ShrincsGolfCandidate.S2795.PairR0Def
/-! # Laws from checked tables (`PairED.lean`) -/
/-! # From the integer laws to the statements of rounds 0 and 1 -/
namespace P512G
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option maxRecDepth 100000
open ShrincsGolfCandidate.M167_2832.OccFirewall (umean umean_const umean_mono umean_nonneg)
open P512S (hs agree1 dx L16 Wd0 Wd1 dig0 dig1 covZ0 covZ1 frZ0 frZ1 pz pz2 pz0 pz02)
open Finset
/-! ### Leaf permutations -/
theorem lv_eq4 : ∀ x y : Lf, lv x y = 4 ↔ x = y := by decide
theorem xr_lv : ∀ l x y : Lf, lv (dx l x) (dx l y) = lv x y := by decide +kernel
theorem dx_dx : ∀ l x : Lf, dx l (dx l x) = x := by decide +kernel
theorem dx_0 : ∀ l : Lf, dx l 0 = l := by decide
noncomputable def prm (f : Lf → Lf) (h : ∀ x y, lv (f x) (f y) = lv x y) : Equiv.Perm Lf := Equiv.ofBijective f (Finite.injective_iff_bijective.mp fun x y e => (lv_eq4 x y).mp ((h x y).symm.trans ((lv_eq4 _ _).mpr e)))
def lk (T : List (List (Fin 16))) (e x : Lf) : Lf := (T.getD e.val []).getD x.val 0
/-- Round 1: keeps 0 and 8, moves the class representative to `e`. -/
def tA : List (List (Fin 16)) := [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [0, 1, 3, 2, 4, 5, 6, 7, 8, 9, 11, 10, 12, 13, 14, 15], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11, 13, 12, 14, 15], [0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 10, 11, 14, 15, 12, 13], [0, 1, 2, 3, 7, 6, 4, 5, 8, 9, 10, 11, 15, 14, 12, 13], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [0, 1, 3, 2, 4, 5, 6, 7, 8, 9, 11, 10, 12, 13, 14, 15], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [0, 1, 2, 3, 5, 4, 6, 7, 8, 9, 10, 11, 13, 12, 14, 15], [0, 1, 2, 3, 6, 7, 4, 5, 8, 9, 10, 11, 14, 15, 12, 13], [0, 1, 2, 3, 7, 6, 4, 5, 8, 9, 10, 11, 15, 14, 12, 13]]
def rA (e : Lf) : Lf := [0, 1, 2, 2, 4, 4, 4, 4, 8, 9, 10, 10, 12, 12, 12, 12].getD e.val 0
theorem tA_ok : (∀ e x y, lv (lk tA e x) (lk tA e y) = lv x y) ∧ ∀ e, lk tA e 0 = 0 ∧ lk tA e (rA e) = e ∧ ∀ x, ((lk tA e x = 8 ∨ lk tA e x = dx e 8) ↔ (x = 8 ∨ x = dx (rA e) 8)) ∧ (lk tA e x = e ↔ x = rA e) := by decide +kernel
/-- Round 0: keeps 0 and the last two bits of 0 and `e`. -/
def tZ : List (List (Fin 16)) := [[0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [0, 1, 3, 2, 4, 5, 7, 6, 8, 9, 11, 10, 12, 13, 15, 14], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [0, 1, 3, 2, 4, 5, 7, 6, 8, 9, 11, 10, 12, 13, 15, 14], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], [0, 1, 3, 2, 4, 5, 7, 6, 8, 9, 11, 10, 12, 13, 15, 14], [0, 1, 2, 3, 4, 5, 6, 7, 12, 13, 14, 15, 8, 9, 10, 11], [0, 1, 2, 3, 4, 5, 6, 7, 12, 13, 14, 15, 8, 9, 10, 11], [0, 1, 2, 3, 4, 5, 6, 7, 12, 13, 14, 15, 8, 9, 10, 11], [0, 1, 3, 2, 4, 5, 7, 6, 12, 13, 15, 14, 8, 9, 11, 10]]
def rZ (e : Lf) : Lf := [0, 1, 2, 2, 4, 5, 6, 6, 8, 9, 10, 10, 8, 9, 10, 10].getD e.val 0
theorem tZ_ok : (∀ e x y, lv (lk tZ e x) (lk tZ e y) = lv x y) ∧ ∀ e, lk tZ e 0 = 0 ∧ lk tZ e (rZ e) = e ∧
    ∀ x, (((lk tZ e x).val % 4 = 0 ∨ (lk tZ e x).val % 4 = e.val % 4) ↔ (x.val % 4 = 0 ∨ x.val % 4 = (rZ e).val % 4)) ∧ (lk tZ e x = e ↔ x = rZ e) ∧ (lk tZ e x = 0 ↔ x = 0) := by decide +kernel

section
attribute [local instance 10] Classical.propDecidable
variable {V : Type} [Fintype V] [Nonempty V] {dg : V → ℕ → ℕ}
variable {Z : Type} [Fintype Z] [DecidableEq Z]
theorem hs_ht (l : Lf) (r : Z → Lf) : hs univ {l} r = ht l r := by unfold hs ht; simp
theorem ht_perm (σ : Equiv.Perm Lf) (x : Lf) (r : Z → Lf) : ht (σ x) (fun i => σ (r i)) = ht x r := by unfold ht; simp
/-- Integer law to a mean over the leaves. -/
theorem to_mean (σ : Equiv.Perm Lf) (W : List ℕ) (ω : Lf → ℚ) (ω0 : ∀ x, 0 ≤ ω x) (hω : ∀ x, ω (σ x) ≤ wf W x / 1024) (P : (Z → Lf) → Prop) [DecidablePred P] (p : (Z → Lf) → ℚ) (g : (Z → Lf) → ℤ) {c : ℚ} (hc : 0 < c) (g0 : ∀ r, 0 ≤ g r)
    (hp : ∀ r, p (fun i => σ (r i)) ≤ g r / c) {E Q : ℕ} (hQ : 0 < Q) (law : (∑ r : Z → Lf, if P (fun i => σ (r i)) then g r * ∏ i, (wf W (r i) : ℤ) else 0) * Q ≤ E * ((c.num) * 16384 ^ Fintype.card Z)) (hcn : (c.num : ℚ) = c) :
    umean (Z → Lf) (fun r => if P r then p r * ∏ i, ω (r i) else 0) ≤ E / Q := by
  have e : ∑ r : Z → Lf, (if P r then p r * ∏ i, ω (r i) else 0) = ∑ r : Z → Lf, if P (fun i => σ (r i)) then p (fun i => σ (r i)) * ∏ i, ω (σ (r i)) else 0 :=
    (Equiv.sum_comp (Equiv.arrowCongr (Equiv.refl Z) σ) fun r : Z → Lf => if P r then p r * ∏ i, ω (r i) else 0).symm
  have l : ∑ r : Z → Lf, (if P r then p r * ∏ i, ω (r i) else 0) ≤ (∑ r : Z → Lf, if P (fun i => σ (r i)) then (g r : ℚ) * ∏ i, (wf W (r i) : ℚ) else 0) / (c * 1024 ^ Fintype.card Z) := by
    rw [e, sum_div]
    refine sum_le_sum fun r _ => ?_
    split_ifs
    · have g1 : (0 : ℚ) ≤ g r := by exact_mod_cast g0 r
      calc _ ≤ (g r : ℚ) / c * ∏ i, ((wf W (r i) : ℚ) / 1024) := mul_le_mul (hp r) (prod_le_prod (fun i _ => ω0 _) fun i _ => hω (r i)) (prod_nonneg fun i _ => ω0 _) (by positivity)
        _ = _ := by rw [prod_div_distrib, prod_const, card_univ]; field_simp
    · simp
  have law' : (∑ r : Z → Lf, if P (fun i => σ (r i)) then (g r : ℚ) * ∏ i, (wf W (r i) : ℚ) else 0) * Q ≤ E * (c * 16384 ^ Fintype.card Z) := by
    have : ((_ : ℤ) : ℚ) ≤ ((_ : ℤ) : ℚ) := Int.cast_le.mpr law
    push_cast at this
    rw [hcn] at this
    exact this
  have q0 : (0 : ℚ) < Q := by exact_mod_cast hQ
  unfold umean
  rw [Fintype.card_fun, Fintype.card_fin, div_le_div_iff₀ (by positivity) q0]
  push_cast
  calc _ ≤ (∑ r : Z → Lf, if P (fun i => σ (r i)) then (g r : ℚ) * ∏ i, (wf W (r i) : ℚ) else 0) / (c * 1024 ^ Fintype.card Z) * Q := mul_le_mul_of_nonneg_right l q0.le
    _ = (∑ r : Z → Lf, if P (fun i => σ (r i)) then (g r : ℚ) * ∏ i, (wf W (r i) : ℚ) else 0) * Q / (c * 1024 ^ Fintype.card Z) := by ring
    _ ≤ E * (c * 16384 ^ Fintype.card Z) / (c * 1024 ^ Fintype.card Z) := div_le_div_of_nonneg_right law' (by positivity)
    _ = _ := by rw [show (16384 : ℚ) = 1024 * 16 by norm_num, mul_pow]; field_simp

/-- Coverage of the two codes. -/
theorem ag_lv : ∀ j < 5, ∀ l x : Lf, agree1 j l x ↔ j ≤ lv l x := by unfold agree1; decide +kernel
theorem cov_of {D : V → Fin 4 → ℕ} (hD : ∀ v (j : Fin 4), D v j = dg v j.val) (M : Finset Z) (l : Lf) (r : Z → Lf) (v : M → V) (w : V)
    (H : ∀ j : Fin 4, (∃ i : M, agree1 j l (r i) ∧ (¬ agree1 (j + 1) l (r i) ∨ D w j ≤ D (v i) j)) ∨ ∀ x : L16, agree1 j l x → ¬ agree1 (j + 1) l x → ∃ i, r i = x) : cov dg M (dg w) l r v := fun k hk => by
  have hk := mem_range.mp hk
  rcases H ⟨k, hk⟩ with ⟨i, h1, h2⟩ | h
  · left
    rw [ag_lv k (by omega)] at h1
    refine ⟨i, h1, h2.imp (fun h => ?_) fun h => by rwa [hD, hD] at h⟩
    have := mt (ag_lv (k + 1) (by omega) l (r i)).mpr h; omega
  · right; intro x hx
    have hx := mem_Dk.mp hx
    exact h x ((ag_lv k (by omega) l x).mpr hx.ge) fun h' => by have := (ag_lv (k + 1) (by omega) l x).mp h'; omega
theorem um_ind {p q : V → Prop} [DecidablePred p] (h : ∀ w, p w → q w) : umean V (fun w => if p w then 1 else 0) ≤ ((∑ w, ind (q w) : ℤ) : ℚ) / Fintype.card V := by
  unfold umean
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  push_cast
  refine sum_le_sum fun w _ => ?_
  split_ifs with c
  · rw [ind_t (h w c)]; norm_num
  · exact_mod_cast ind_nonneg _
/-- Two targets. -/
theorem p2_le {F G : (M : Finset Z) → (r : Z → Lf) → (M → V) → ℚ} (M : Finset Z) (l m : Lf) (r : Z → Lf) (G0 : ∀ v, 0 ≤ G M r v)
    (hF : ∀ v, F M r v ≤ ((∑ w, ind (cov dg M (dg w) l r v) : ℤ) : ℚ) / Fintype.card V) (hG : ∀ v, G M r v ≤ ((∑ w, ind (cov dg M (dg w) m r v) : ℤ) : ℚ) / Fintype.card V) :
    umean (M → V) (fun v => F M r v * G M r v) ≤ (cn2 dg M l m r : ℚ) / (Fintype.card V : ℚ) ^ (M.card + 2) := by
  have c0 : (0 : ℚ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have e : (cn2 dg M l m r : ℚ) = ∑ v : M → V, ((∑ w, ind (cov dg M (dg w) l r v) : ℤ) : ℚ) * ((∑ w, ind (cov dg M (dg w) m r v) : ℤ) : ℚ) := by
    unfold cn2; push_cast; exact sum_congr rfl fun v _ => by rw [sum_mul_sum]
  unfold umean
  rw [Fintype.card_fun, Fintype.card_coe, e, div_le_div_iff₀ (by positivity) (by positivity)]
  push_cast
  rw [pow_add]
  calc _ ≤ (∑ v : M → V, ((∑ w, ind (cov dg M (dg w) l r v) : ℤ) : ℚ) / Fintype.card V * (((∑ w, ind (cov dg M (dg w) m r v) : ℤ) : ℚ) / Fintype.card V)) * ((Fintype.card V : ℚ) ^ M.card * (Fintype.card V : ℚ) ^ 2) :=
        mul_le_mul_of_nonneg_right (sum_le_sum fun v _ => mul_le_mul (hF v) (hG v) (G0 v) (div_nonneg (by exact_mod_cast sum_nonneg fun _ _ => ind_nonneg _) c0.le)) (by positivity)
    _ = _ := by
      rw [sum_mul, sum_mul]
      exact sum_congr rfl fun v _ => by push_cast; field_simp
/-- One target. -/
theorem p1_le {F : (M : Finset Z) → (r : Z → Lf) → (M → V) → ℚ} (M : Finset Z) (l : Lf) (r : Z → Lf) (hF : ∀ v, F M r v ≤ ((∑ w, ind (cov dg M (dg w) l r v) : ℤ) : ℚ) / Fintype.card V) :
    umean (M → V) (fun v => F M r v) ≤ ((∑ w, ∑ v : M → V, ind (cov dg M (dg w) l r v) : ℤ) : ℚ) / (Fintype.card V : ℚ) ^ (M.card + 1) := by
  have c0 : (0 : ℚ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  unfold umean
  rw [Fintype.card_fun, Fintype.card_coe, sum_comm, div_le_div_iff₀ (by positivity) (by positivity)]
  push_cast
  rw [pow_succ]
  calc _ ≤ (∑ v : M → V, ((∑ w, ind (cov dg M (dg w) l r v) : ℤ) : ℚ) / Fintype.card V) * ((Fintype.card V : ℚ) ^ M.card * Fintype.card V) := mul_le_mul_of_nonneg_right (sum_le_sum fun v _ => hF v) (by positivity)
    _ = _ := by rw [← sum_div]; push_cast; field_simp
end
end P512G
/-! # Final form of the laws -/
namespace P512G
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option maxRecDepth 100000
open ShrincsGolfCandidate.M167_2832.OccFirewall (umean umean_const umean_mono umean_nonneg)
open P512S (hs agree1 dx L16 Wd0 Wd1 dig0 dig1 covZ0 covZ1 frZ0 frZ1 pz pz2 pz0 pz02 Tb3 Tb4 wt)
open Finset
def D0 (v : Wd0) (k : ℕ) : ℕ := let t := P512S.WL0.getD v.val (0, 0, 0, 0); if k = 0 then t.1 else if k = 1 then t.2.1 else if k = 2 then t.2.2.1 else if k = 3 then t.2.2.2 else 0
def D1 (v : Wd1) (k : ℕ) : ℕ := let t := P512S.WL1.getD v.val (0, 0, 0, 0); if k = 0 then t.1 else if k = 1 then t.2.1 else if k = 2 then t.2.2.1 else if k = 3 then t.2.2.2 else 0
theorem dig0_eq (v : Wd0) (j : Fin 4) : dig0 v j = D0 v j.val := by fin_cases j <;> rfl
theorem dig1_eq (v : Wd1) (j : Fin 4) : dig1 v j = D1 v j.val := by fin_cases j <;> rfl
theorem card0 : Fintype.card Wd0 = 255 := Fintype.card_fin 255
theorem card1 : Fintype.card Wd1 = 255 := Fintype.card_fin 255
private theorem cd0_le : ∀ v : Wd0, ∀ k : Fin 4, D0 v k.val ≤ get 0 [4, 6, 8, 8] k.val := by decide +kernel
private theorem cd1_le : ∀ v : Wd1, ∀ k : Fin 4, D1 v k.val ≤ get 0 [6, 7, 7, 4] k.val := by decide +kernel
private def delta4 (NT : T4) (a b c d : ℕ) : ℤ :=
  (g4 NT (a+1) (b+1) (c+1) (d+1) : ℤ) - g4 NT (a+1) (b+1) (c+1) d
  - g4 NT (a+1) (b+1) c (d+1) + g4 NT (a+1) (b+1) c d
  - g4 NT (a+1) b (c+1) (d+1) + g4 NT (a+1) b (c+1) d
  + g4 NT (a+1) b c (d+1) - g4 NT (a+1) b c d
  - g4 NT a (b+1) (c+1) (d+1) + g4 NT a (b+1) (c+1) d
  + g4 NT a (b+1) c (d+1) - g4 NT a (b+1) c d
  + g4 NT a b (c+1) (d+1) - g4 NT a b (c+1) d
  - g4 NT a b c (d+1) + g4 NT a b c d

private def checkD (NT : T4) (a b c : ℕ) (L : List (ℕ × ℕ × ℕ × ℕ)) : ℕ → Bool
  | 0 => true
  | d + 1 => checkD NT a b c L d && (delta4 NT a b c d == (L.countP (fun t => t.2.2.2 == d) : ℤ))

private def checkC (NT : T4) (a b D : ℕ) (L : List (ℕ × ℕ × ℕ × ℕ)) : ℕ → Bool
  | 0 => true
  | c + 1 => checkC NT a b D L c && checkD NT a b c (L.filter (fun t => t.2.2.1 == c)) D

private def checkB (NT : T4) (a C D : ℕ) (L : List (ℕ × ℕ × ℕ × ℕ)) : ℕ → Bool
  | 0 => true
  | b + 1 => checkB NT a C D L b && checkC NT a b D (L.filter (fun t => t.2.1 == b)) C

private def checkA (NT : T4) (B C D : ℕ) (L : List (ℕ × ℕ × ℕ × ℕ)) : ℕ → Bool
  | 0 => true
  | a + 1 => checkA NT B C D L a && checkB NT a C D (L.filter (fun t => t.1 == a)) B

private def zeroFaces (NT : T4) (A B C D : ℕ) : Bool :=
  (List.range (B + 1)).all (fun b => (List.range (C + 1)).all (fun c => (List.range (D + 1)).all (fun d => g4 NT 0 b c d == 0))) &&
  (List.range (A + 1)).all (fun a => (List.range (C + 1)).all (fun c => (List.range (D + 1)).all (fun d => g4 NT a 0 c d == 0))) &&
  (List.range (A + 1)).all (fun a => (List.range (B + 1)).all (fun b => (List.range (D + 1)).all (fun d => g4 NT a b 0 d == 0))) &&
  (List.range (A + 1)).all (fun a => (List.range (B + 1)).all (fun b => (List.range (C + 1)).all (fun c => g4 NT a b c 0 == 0)))

private theorem checkD_ok {NT : T4} {a b c : ℕ} {L : List (ℕ × ℕ × ℕ × ℕ)} :
    ∀ {D}, checkD NT a b c L D = true → ∀ d < D, delta4 NT a b c d = (L.countP (fun t => t.2.2.2 == d) : ℤ)
  | 0, _, _, hd => absurd hd (Nat.not_lt_zero _)
  | D + 1, h, d, hd => by
    simp only [checkD, Bool.and_eq_true, beq_iff_eq] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hd with hlt | rfl
    · exact checkD_ok h.1 d hlt
    · exact h.2

private theorem checkC_ok {NT : T4} {a b D : ℕ} {L : List (ℕ × ℕ × ℕ × ℕ)} :
    ∀ {C}, checkC NT a b D L C = true → ∀ c < C, ∀ d < D,
      delta4 NT a b c d = (L.countP (fun t => (t.2.2.1 == c) && (t.2.2.2 == d)) : ℤ)
  | 0, _, _, hc, _, _ => absurd hc (Nat.not_lt_zero _)
  | C + 1, h, c, hc, d, hd => by
    simp only [checkC, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hc with hlt | rfl
    · exact checkC_ok h.1 c hlt d hd
    · rw [checkD_ok h.2 d hd, List.countP_filter]
      congr 2; ext t; exact Bool.and_comm _ _

private theorem checkB_ok {NT : T4} {a C D : ℕ} {L : List (ℕ × ℕ × ℕ × ℕ)} :
    ∀ {B}, checkB NT a C D L B = true → ∀ b < B, ∀ c < C, ∀ d < D,
      delta4 NT a b c d = (L.countP (fun t => (t.2.1 == b) && (t.2.2.1 == c) && (t.2.2.2 == d)) : ℤ)
  | 0, _, _, hb, _, _, _, _ => absurd hb (Nat.not_lt_zero _)
  | B + 1, h, b, hb, c, hc, d, hd => by
    simp only [checkB, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hb with hlt | rfl
    · exact checkB_ok h.1 b hlt c hc d hd
    · rw [checkC_ok h.2 c hc d hd, List.countP_filter]
      congr 2; ext t; cases (t.2.1 == b) <;> cases (t.2.2.1 == c) <;> cases (t.2.2.2 == d) <;> rfl

private theorem checkA_ok {NT : T4} {B C D : ℕ} {L : List (ℕ × ℕ × ℕ × ℕ)} :
    ∀ {A}, checkA NT B C D L A = true → ∀ a < A, ∀ b < B, ∀ c < C, ∀ d < D,
      delta4 NT a b c d = (L.countP (fun t => (t.1 == a) && (t.2.1 == b) && (t.2.2.1 == c) && (t.2.2.2 == d)) : ℤ)
  | 0, _, _, ha, _, _, _, _, _, _ => absurd ha (Nat.not_lt_zero _)
  | A + 1, h, a, ha, b, hb, c, hc, d, hd => by
    simp only [checkA, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp ha with hlt | rfl
    · exact checkA_ok h.1 a hlt b hb c hc d hd
    · rw [checkB_ok h.2 b hb c hc d hd, List.countP_filter]
      congr 2; ext t; cases (t.1 == a) <;> cases (t.2.1 == b) <;> cases (t.2.2.1 == c) <;> cases (t.2.2.2 == d) <;> rfl

private def cntBox (L : List (ℕ × ℕ × ℕ × ℕ)) (a b c d : ℕ) : ℕ :=
  L.countP (fun t => decide (t.1 < a ∧ t.2.1 < b ∧ t.2.2.1 < c ∧ t.2.2.2 < d))

private theorem delta4_cntBox (L : List (ℕ × ℕ × ℕ × ℕ)) (a b c d : ℕ) :
    (cntBox L (a+1) (b+1) (c+1) (d+1) : ℤ) - cntBox L (a+1) (b+1) (c+1) d
    - cntBox L (a+1) (b+1) c (d+1) + cntBox L (a+1) (b+1) c d
    - cntBox L (a+1) b (c+1) (d+1) + cntBox L (a+1) b (c+1) d
    + cntBox L (a+1) b c (d+1) - cntBox L (a+1) b c d
    - cntBox L a (b+1) (c+1) (d+1) + cntBox L a (b+1) (c+1) d
    + cntBox L a (b+1) c (d+1) - cntBox L a (b+1) c d
    + cntBox L a b (c+1) (d+1) - cntBox L a b (c+1) d
    - cntBox L a b c (d+1) + cntBox L a b c d =
    (L.countP (fun t => (t.1 == a) && (t.2.1 == b) && (t.2.2.1 == c) && (t.2.2.2 == d)) : ℤ) := by
  induction L with
  | nil => simp [cntBox]
  | cons t ts ih =>
    simp only [cntBox, List.countP_cons, decide_eq_true_eq, Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero] at ih ⊢
    have h1 : ∀ (p q r s : Prop) [Decidable p] [Decidable q] [Decidable r] [Decidable s],
        (if p ∧ q ∧ r ∧ s then (1 : ℤ) else 0) =
        (if p then (1 : ℤ) else 0) * (if q then 1 else 0) * (if r then 1 else 0) * (if s then 1 else 0) :=
      fun p q r s _ _ _ _ => by by_cases hp : p <;> by_cases hq : q <;> by_cases hr : r <;> by_cases hs : s <;> simp [hp, hq, hr, hs]
    have hstep : ∀ x y : ℕ, ((if x < y + 1 then (1 : ℤ) else 0) - (if x < y then 1 else 0)) = if x = y then 1 else 0 := fun x y => by
      split_ifs <;> omega
    have hfac :
      ((if t.1 < a+1 then (1:ℤ) else 0) - (if t.1 < a then 1 else 0)) *
      ((if t.2.1 < b+1 then (1:ℤ) else 0) - (if t.2.1 < b then 1 else 0)) *
      ((if t.2.2.1 < c+1 then (1:ℤ) else 0) - (if t.2.2.1 < c then 1 else 0)) *
      ((if t.2.2.2 < d+1 then (1:ℤ) else 0) - (if t.2.2.2 < d then 1 else 0)) =
      (if ((t.1 == a) && (t.2.1 == b) && (t.2.2.1 == c) && (t.2.2.2 == d)) = true then (1 : ℤ) else 0) := by
      rw [hstep, hstep, hstep, hstep]
      simp only [Bool.and_eq_true, beq_iff_eq]
      by_cases h1 : t.1 = a <;> by_cases h2 : t.2.1 = b <;> by_cases h3 : t.2.2.1 = c <;> by_cases h4 : t.2.2.2 = d <;> simp [h1, h2, h3, h4]
    simp only [h1]
    linarith [hfac]

private theorem g4_eq_cntBox {NT : T4} {A B C D : ℕ} {L : List (ℕ × ℕ × ℕ × ℕ)}
    (hz : zeroFaces NT A B C D = true) (hA : checkA NT B C D L A = true) :
    ∀ a ≤ A, ∀ b ≤ B, ∀ c ≤ C, ∀ d ≤ D, g4 NT a b c d = cntBox L a b c d := by
  simp only [zeroFaces, Bool.and_eq_true, List.all_eq_true, List.mem_range, beq_iff_eq] at hz
  obtain ⟨⟨⟨hz0, hz1⟩, hz2⟩, hz3⟩ := hz
  have hD := checkA_ok hA
  intro a ha
  induction a with
  | zero =>
    intro b hb c hc d hd
    rw [hz0 b (Nat.lt_succ_of_le hb) c (Nat.lt_succ_of_le hc) d (Nat.lt_succ_of_le hd)]
    simp [cntBox]
  | succ a iha =>
    intro b hb
    induction b with
    | zero =>
      intro c hc d hd
      rw [hz1 (a+1) (Nat.lt_succ_of_le ha) c (Nat.lt_succ_of_le hc) d (Nat.lt_succ_of_le hd)]
      simp [cntBox]
    | succ b ihb =>
      intro c hc
      induction c with
      | zero =>
        intro d hd
        rw [hz2 (a+1) (Nat.lt_succ_of_le ha) (b+1) (Nat.lt_succ_of_le hb) d (Nat.lt_succ_of_le hd)]
        simp [cntBox]
      | succ c ihc =>
        intro d hd
        induction d with
        | zero =>
          rw [hz3 (a+1) (Nat.lt_succ_of_le ha) (b+1) (Nat.lt_succ_of_le hb) (c+1) (Nat.lt_succ_of_le hc)]
          simp [cntBox]
        | succ d ihd =>
          have e0 := iha (Nat.le_of_succ_le ha) (b+1) hb (c+1) hc (d+1) hd
          have e1 := iha (Nat.le_of_succ_le ha) (b+1) hb (c+1) hc d (Nat.le_of_succ_le hd)
          have e2 := iha (Nat.le_of_succ_le ha) (b+1) hb c (Nat.le_of_succ_le hc) (d+1) hd
          have e3 := iha (Nat.le_of_succ_le ha) (b+1) hb c (Nat.le_of_succ_le hc) d (Nat.le_of_succ_le hd)
          have e4 := iha (Nat.le_of_succ_le ha) b (Nat.le_of_succ_le hb) (c+1) hc (d+1) hd
          have e5 := iha (Nat.le_of_succ_le ha) b (Nat.le_of_succ_le hb) (c+1) hc d (Nat.le_of_succ_le hd)
          have e6 := iha (Nat.le_of_succ_le ha) b (Nat.le_of_succ_le hb) c (Nat.le_of_succ_le hc) (d+1) hd
          have e7 := iha (Nat.le_of_succ_le ha) b (Nat.le_of_succ_le hb) c (Nat.le_of_succ_le hc) d (Nat.le_of_succ_le hd)
          have e8 := ihb (Nat.le_of_succ_le hb) (c+1) hc (d+1) hd
          have e9 := ihb (Nat.le_of_succ_le hb) (c+1) hc d (Nat.le_of_succ_le hd)
          have e10 := ihb (Nat.le_of_succ_le hb) c (Nat.le_of_succ_le hc) (d+1) hd
          have e11 := ihb (Nat.le_of_succ_le hb) c (Nat.le_of_succ_le hc) d (Nat.le_of_succ_le hd)
          have e12 := ihc (Nat.le_of_succ_le hc) (d+1) hd
          have e13 := ihc (Nat.le_of_succ_le hc) d (Nat.le_of_succ_le hd)
          have e14 := ihd (Nat.le_of_succ_le hd)
          have hdel := hD a ha b hb c hc d hd
          have hbox := delta4_cntBox L a b c d
          unfold delta4 at hdel
          omega

private theorem card_filter_eq_cntBox {L : List (ℕ × ℕ × ℕ × ℕ)} (hL : L.length = 255) (a b c d : ℕ) :
    (Finset.univ.filter fun w : Fin 255 =>
      let t := L.getD w.val (0, 0, 0, 0); t.1 < a ∧ t.2.1 < b ∧ t.2.2.1 < c ∧ t.2.2.2 < d).card =
    cntBox L a b c d := by
  unfold cntBox
  rw [Finset.card_filter, Fin.sum_univ_def, List.countP_eq_length_filter]
  have h1 : ∀ l : List (ℕ × ℕ × ℕ × ℕ),
      (List.finRange l.length |>.map (fun w => if (l.getD w.val (0,0,0,0)).1 < a ∧ (l.getD w.val (0,0,0,0)).2.1 < b ∧ (l.getD w.val (0,0,0,0)).2.2.1 < c ∧ (l.getD w.val (0,0,0,0)).2.2.2 < d then 1 else 0)).sum =
      (l.filter fun t => decide (t.1 < a ∧ t.2.1 < b ∧ t.2.2.1 < c ∧ t.2.2.2 < d)).length := by
    intro l
    induction l with
    | nil => simp
    | cons x xs ih =>
      rw [List.length_cons, List.finRange_succ, List.map_cons, List.sum_cons, List.map_map]
      simp only [Function.comp_def, Fin.val_zero, Fin.val_succ, List.getD_cons_zero, List.getD_cons_succ, List.filter_cons]
      rw [ih]
      by_cases h : x.1 < a ∧ x.2.1 < b ∧ x.2.2.1 < c ∧ x.2.2.2 < d <;> simp [h, Nat.add_comm]
  have h2 := h1 L
  generalize hn : L.length = n at h2
  rw [hL] at hn; subst hn
  exact h2

private theorem cd0_zero : zeroFaces N0 5 7 9 9 = true := by decide +kernel
private theorem cd0_chk : checkA N0 7 9 9 P512S.WL0 5 = true := by decide +kernel
private theorem cd1_zero : zeroFaces N1 7 8 8 5 = true := by decide +kernel
private theorem cd1_chk : checkA N1 8 8 5 P512S.WL1 7 = true := by decide +kernel
private theorem wl0_len : P512S.WL0.length = 255 := by decide
private theorem wl1_len : P512S.WL1.length = 255 := by decide

private theorem cd0_N : ∀ a : Fin 6, ∀ b : Fin 8, ∀ c : Fin 10, ∀ d : Fin 10,
    g4 N0 a.val b.val c.val d.val = (Finset.univ.filter fun w : Wd0 => D0 w 0 < a.val ∧ D0 w 1 < b.val ∧ D0 w 2 < c.val ∧ D0 w 3 < d.val).card := fun a b c d => by
  rw [g4_eq_cntBox cd0_zero cd0_chk a.val (by omega) b.val (by omega) c.val (by omega) d.val (by omega)]
  exact (card_filter_eq_cntBox wl0_len a.val b.val c.val d.val).symm

private theorem cd1_N : ∀ a : Fin 8, ∀ b : Fin 9, ∀ c : Fin 9, ∀ d : Fin 6,
    g4 N1 a.val b.val c.val d.val = (Finset.univ.filter fun w : Wd1 => D1 w 0 < a.val ∧ D1 w 1 < b.val ∧ D1 w 2 < c.val ∧ D1 w 3 < d.val).card := fun a b c d => by
  rw [g4_eq_cntBox cd1_zero cd1_chk a.val (by omega) b.val (by omega) c.val (by omega) d.val (by omega)]
  exact (card_filter_eq_cntBox wl1_len a.val b.val c.val d.val).symm
private theorem nn_card {V : Type} [Fintype V] (dg : V → ℕ → ℕ) (t : ℕ → ℕ) :
    ((Finset.univ.filter fun w : V => dg w 0 < t 0 ∧ dg w 1 < t 1 ∧ dg w 2 < t 2 ∧ dg w 3 < t 3).card : ℤ) = NN dg t := by
  unfold NN; rw [Finset.card_filter]; push_cast
  refine Finset.sum_congr rfl fun w _ => ?_
  have hiff : (dg w 0 < t 0 ∧ dg w 1 < t 1 ∧ dg w 2 < t 2 ∧ dg w 3 < t 3) ↔ ∀ k < 4, dg w k < t k := by
    constructor
    · intro h k hk; have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
      rcases this with rfl | rfl | rfl | rfl <;> [exact h.1; exact h.2.1; exact h.2.2.1; exact h.2.2.2]
    · intro h; exact ⟨h 0 (by norm_num), h 1 (by norm_num), h 2 (by norm_num), h 3 (by norm_num)⟩
  by_cases h : dg w 0 < t 0 ∧ dg w 1 < t 1 ∧ dg w 2 < t 2 ∧ dg w 3 < t 3
  · rw [if_pos h, ind_t (hiff.mp h)]
  · rw [if_neg h, ind_f (fun h' => h (hiff.mpr h'))]
theorem cd0 : CdOk D0 [4, 6, 8, 8] N0 where
  le v k hk := cd0_le v ⟨k, hk⟩
  N t ht := by
    have h0 : t 0 < 6 := Nat.lt_succ_of_le (ht 0 (by norm_num))
    have h1 : t 1 < 8 := Nat.lt_succ_of_le (ht 1 (by norm_num))
    have h2 : t 2 < 10 := Nat.lt_succ_of_le (ht 2 (by norm_num))
    have h3 : t 3 < 10 := Nat.lt_succ_of_le (ht 3 (by norm_num))
    rw [cd0_N ⟨t 0, h0⟩ ⟨t 1, h1⟩ ⟨t 2, h2⟩ ⟨t 3, h3⟩]; exact nn_card D0 t
theorem cd1 : CdOk D1 [6, 7, 7, 4] N1 where
  le v k hk := cd1_le v ⟨k, hk⟩
  N t ht := by
    have h0 : t 0 < 8 := Nat.lt_succ_of_le (ht 0 (by norm_num))
    have h1 : t 1 < 9 := Nat.lt_succ_of_le (ht 1 (by norm_num))
    have h2 : t 2 < 9 := Nat.lt_succ_of_le (ht 2 (by norm_num))
    have h3 : t 3 < 6 := Nat.lt_succ_of_le (ht 3 (by norm_num))
    rw [cd1_N ⟨t 0, h0⟩ ⟨t 1, h1⟩ ⟨t 2, h2⟩ ⟨t 3, h3⟩]; exact nn_card D1 t
instance : Nonempty Wd0 := Fintype.card_pos_iff.mp (by rw [card0]; norm_num)
instance : Nonempty Wd1 := Fintype.card_pos_iff.mp (by rw [card1]; norm_num)
section
attribute [local instance 10] Classical.propDecidable
variable {Z : Type} [Fintype Z] [DecidableEq Z]
theorem fr1_le (M : Finset Z) (l : Lf) (r : Z → Lf) (v : M → Wd1) : frZ1 M l r v ≤ ((∑ w, ind (cov D1 M (D1 w) l r v) : ℤ) : ℚ) / Fintype.card Wd1 := um_ind fun w h => cov_of dig1_eq M l r v w h.1
theorem fr0_le (M : Finset Z) (l : Lf) (r : Z → Lf) (v : M → Wd0) : frZ0 M l r v ≤ ((∑ w, ind (cov D0 M (D0 w) l r v) : ℤ) : ℚ) / Fintype.card Wd0 := um_ind fun w h => cov_of dig0_eq M l r v w h.1
theorem fr0_nonneg (M : Finset Z) (l : Lf) (r : Z → Lf) (v : M → Wd0) : 0 ≤ frZ0 M l r v := umean_nonneg fun _ => by split_ifs <;> norm_num
theorem pz2_le (M : Finset Z) (l m : Lf) (r : Z → Lf) : pz2 M l m r ≤ (cn2 D1 M l m r : ℚ) / (Fintype.card Wd1 : ℚ) ^ (M.card + 2) :=
  p2_le (F := fun M r v => frZ1 M l r v) (G := fun M r v => frZ1 M m r v) M l m r (fun v => P512S.frZ1_nonneg M m r v) (fr1_le M l r) (fr1_le M m r)
theorem pz02_le (M : Finset Z) (l m : Lf) (r : Z → Lf) : pz02 M l m r ≤ (cn2 D0 M l m r : ℚ) / (Fintype.card Wd0 : ℚ) ^ (M.card + 2) :=
  p2_le (F := fun M r v => frZ0 M l r v) (G := fun M r v => frZ0 M m r v) M l m r (fun v => fr0_nonneg M m r v) (fr0_le M l r) (fr0_le M m r)
theorem pz_le (M : Finset Z) (l : Lf) (r : Z → Lf) : pz M l r ≤ ((∑ w, ∑ v : M → Wd1, ind (cov D1 M (D1 w) l r v) : ℤ) : ℚ) / (Fintype.card Wd1 : ℚ) ^ (M.card + 1) := p1_le (F := fun M r v => frZ1 M l r v) M l r (fr1_le M l r)
theorem pz0_le (M : Finset Z) (l : Lf) (r : Z → Lf) : pz0 M l r ≤ ((∑ w, ∑ v : M → Wd0, ind (cov D0 M (D0 w) l r v) : ℤ) : ℚ) / (Fintype.card Wd0 : ℚ) ^ (M.card + 1) := p1_le (F := fun M r v => frZ0 M l r v) M l r (fr0_le M l r)

variable {V : Type} [Fintype V] [Nonempty V] {dg : V → ℕ → ℕ}
theorem cn2_aut {σ : Equiv.Perm Lf} (h : Aut σ) (M : Finset Z) (l m : Lf) (r : Z → Lf) : cn2 dg M (σ l) (σ m) (fun i => σ (r i)) = cn2 dg M l m r :=
  sum_congr rfl fun v _ => sum_congr rfl fun w _ => sum_congr rfl fun y _ => by rw [ind_iff (cov_aut h M (dg w) l r v), ind_iff (cov_aut h M (dg y) m r v)]

/-- Two leaves, any permutation of the leaves. -/
theorem fin2 {cp : List ℕ} {NT : T4} (hc : CdOk dg cp NT) {A n q B P Q d : ℕ} {W : List ℕ} {T : List (List ℕ)} {G : List T4} {C : List (List T4)} {e : Lf} (he : e ≠ 0) (hd : lv 0 e = d) (hG : gTB NT cp d = G) (hC : gTC NT cp d = C)
    (hA : A ≤ 30) (hn : n ≤ 30) (hq : q < 29) (hQ : 0 < Q) (ck : chT A n q (Fintype.card V) B P Q W e.val d G C T = true) (M : Finset Z) (hZ : Fintype.card Z ≤ q) (hb : M.card < A → Fintype.card Z - M.card < n) {x z : ℕ} (hx : x + z ≤ Fintype.card Z)
    {σ : Equiv.Perm Lf} (hσ : Aut σ) (ω : Lf → ℚ) (ω0 : ∀ x, 0 ≤ ω x) (hω : ∀ x, ω (σ x) ≤ wf W x / 1024) (p : (Z → Lf) → ℚ) (hp : ∀ r, p r ≤ (cn2 dg M (σ 0) (σ e) r : ℚ) / (Fintype.card V : ℚ) ^ (M.card + 2)) :
    umean (Z → Lf) (fun r => if hs univ {σ 0} r = x ∧ hs univ {σ e} r = z then p r * ∏ i, ω (r i) else 0) ≤ rd A P T M.card (Fintype.card Z - M.card) (29 * x + z) / Q := by
  have c0 : (0 : ℚ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have cn : ((Fintype.card V : ℚ) ^ (M.card + 2)).num = (Fintype.card V : ℤ) ^ (M.card + 2) := by rw [show (Fintype.card V : ℚ) ^ (M.card + 2) = ((Fintype.card V ^ (M.card + 2) : ℕ) : ℚ) by push_cast; rfl, Rat.num_natCast]; push_cast; rfl
  refine to_mean σ W ω ω0 hω (fun r => hs univ {σ 0} r = x ∧ hs univ {σ e} r = z) p (fun r => cn2 dg M 0 e r) (c := (Fintype.card V : ℚ) ^ (M.card + 2)) (by positivity) (fun r => cn2_nonneg M 0 e r) (fun r => (hp _).trans_eq (by rw [cn2_aut hσ])) hQ ?_ (by rw [cn]; push_cast; rfl)
  rw [cn]
  simp only [hs_ht, ht_perm]
  exact law2 hc he hd hG hC hA hn hq ck M hZ hb hx
/-- One leaf, `m` target words. -/
theorem fin1 {cp : List ℕ} {NT : T4} (hc : CdOk dg cp NT) {Tt : Type} [Fintype Tt] {m : ℕ} {zt : Tt → ℕ → ℕ} (hT : Tg cp NT m zt) {A n q B P Q : ℕ} {W : List ℕ} {T : List (List ℕ)} {G : List (List (List ℕ))} (hG : grT NT cp m = G) (hm : m ≤ 2) (hcT : Fintype.card Tt = Fintype.card V ^ m)
    (hA : 2 ≤ A) (hn : n ≤ 30) (hQ : 0 < Q) (ck : chO A n q (Fintype.card V) m B P Q W G T = true) (M : Finset Z) (hZ : Fintype.card Z ≤ q) (hb : M.card < A → Fintype.card Z - M.card < n) {x : ℕ} (hx : x ≤ Fintype.card Z)
    {σ : Equiv.Perm Lf} (hσ : Aut σ) (ω : Lf → ℚ) (ω0 : ∀ x, 0 ≤ ω x) (hω : ∀ x, ω (σ x) ≤ wf W x / 1024) (p : (Z → Lf) → ℚ) (hp : ∀ r, p r ≤ ((∑ τ, ∑ v : M → V, ind (cov dg M (zt τ) (σ 0) r v) : ℤ) : ℚ) / (Fintype.card V : ℚ) ^ (M.card + m)) :
    umean (Z → Lf) (fun r => if hs univ {σ 0} r = x then p r * ∏ i, ω (r i) else 0) ≤ rd A P T M.card (Fintype.card Z - M.card) x / Q := by
  have c0 : (0 : ℚ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have cn : ((Fintype.card V : ℚ) ^ (M.card + m)).num = (Fintype.card V : ℤ) ^ (M.card + m) := by rw [show (Fintype.card V : ℚ) ^ (M.card + m) = ((Fintype.card V ^ (M.card + m) : ℕ) : ℚ) by push_cast; rfl, Rat.num_natCast]; push_cast; rfl
  refine to_mean σ W ω ω0 hω (fun r => hs univ {σ 0} r = x) p (fun r => ∑ τ, ∑ v : M → V, ind (cov dg M (zt τ) 0 r v)) (c := (Fintype.card V : ℚ) ^ (M.card + m)) (by positivity) (fun r => sum_nonneg fun _ _ => sum_nonneg fun _ _ => ind_nonneg _) (fun r => (hp _).trans_eq (by
    congr 2; exact sum_congr rfl fun τ _ => sum_congr rfl fun v _ => ind_iff (cov_aut hσ M (zt τ) 0 r v))) hQ ?_ (by rw [cn]; push_cast; rfl)
  rw [cn]
  simp only [hs_ht, ht_perm]
  exact law1 hc hT hG hm hcT hn ck M hZ hb hx hA
/-- Two words of one leaf. -/
theorem cn2_mx (M : Finset Z) (l : Lf) (r : Z → Lf) : cn2 dg M l l r = ∑ p : V × V, ∑ v : M → V, ind (cov dg M (mxd dg p.1 p.2) l r v) := by
  rw [Fintype.sum_prod_type]
  unfold cn2
  rw [sum_comm]
  refine sum_congr rfl fun w _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun y _ => sum_congr rfl fun v _ => ?_
  rw [← ind_and]
  refine ind_iff ⟨fun ⟨H1, H2⟩ k hk => ?_, fun H => ⟨fun k hk => (H k hk).imp (fun ⟨i, h1, h2⟩ => ⟨i, h1, h2.imp id fun h => (le_max_left _ _).trans h⟩) id, fun k hk => (H k hk).imp (fun ⟨i, h1, h2⟩ => ⟨i, h1, h2.imp id fun h => (le_max_right _ _).trans h⟩) id⟩⟩
  rcases H1 k hk with ⟨i, hi⟩ | h
  · rcases H2 k hk with ⟨i', hi'⟩ | h
    · left
      rcases le_total (dg w k) (dg y k) with c | c
      · exact ⟨i', hi'.1, hi'.2.imp id fun h => max_le (c.trans h) h⟩
      · exact ⟨i, hi.1, hi.2.imp id fun h => max_le h (c.trans h)⟩
    · exact Or.inr h
  · exact Or.inr h

/-! ### Permutations that start with a given leaf -/
noncomputable def sg (f : Lf → Lf) (h : ∀ x y, lv (f x) (f y) = lv x y) (l : Lf) : Equiv.Perm Lf := prm (fun x => dx l (f x)) fun x y => by rw [xr_lv, h]
theorem sg_aut (f : Lf → Lf) (h) (l : Lf) : Aut (sg f h l) := fun x y => by change lv (dx l (f x)) (dx l (f y)) = _; rw [xr_lv, h]
theorem sg_ap (f : Lf → Lf) (h) (l x : Lf) : sg f h l x = dx l (f x) := rfl
noncomputable def sA (e l : Lf) : Equiv.Perm Lf := sg (lk tA e) (tA_ok.1 e) l
noncomputable def sZ (e l : Lf) : Equiv.Perm Lf := sg (lk tZ e) (tZ_ok.1 e) l
theorem sA_0 (e l : Lf) : sA e l 0 = l := by unfold sA; rw [sg_ap, (tA_ok.2 e).1, dx_0]
theorem sA_e (e l : Lf) : sA e l (rA e) = dx l e := by unfold sA; rw [sg_ap, (tA_ok.2 e).2.1]
theorem sZ_0 (e l : Lf) : sZ e l 0 = l := by unfold sZ; rw [sg_ap, (tZ_ok.2 e).1, dx_0]
theorem sZ_e (e l : Lf) : sZ e l (rZ e) = dx l e := by unfold sZ; rw [sg_ap, (tZ_ok.2 e).2.1]
theorem dxc : ∀ l m : Lf, dx l (dx l m) = m ∧ dx l 8 = l + 8 ∧ dx l (dx (dx l m) 8) = m + 8 ∧ (dx l m = 0 ↔ m = l) ∧ (dx l m = 8 ↔ m = l + 8) := by decide +kernel
theorem dx_inj : ∀ l x y : Lf, dx l x = dx l y ↔ x = y := by decide +kernel
end
end P512G
/-! # Second moments -/
namespace P512G
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option maxRecDepth 100000
open Finset Polynomial
section
attribute [local instance 10] Classical.propDecidable
variable {V : Type} [Fintype V] {dg : V → ℕ → ℕ} {Z : Type} [Fintype Z] [DecidableEq Z]
/-- Covered words of one owner, all own words. -/
noncomputable def c1 (dg : V → ℕ → ℕ) (M : Finset Z) (l : Lf) (r : Z → Lf) : ℤ := ∑ w, ∑ v : M → V, ind (cov dg M (dg w) l r v)
/-- No level of `U` complete. -/
def nfl (U : Finset ℕ) (r : Z → Lf) : Prop := ∀ j ∈ U, ¬ ∀ x ∈ Dk 0 j, ∃ i, r i = x
theorem nfl_un (K L : Finset ℕ) (r : Z → Lf) : ind (nfl K r) * ind (nfl L r) = ind (nfl (K ∪ L) r) := by
  rw [← ind_and]
  exact ind_iff ⟨fun H j hj => (mem_union.mp hj).elim (H.1 j) (H.2 j), fun H => ⟨fun j hj => H j (mem_union_left _ hj), fun j hj => H j (mem_union_right _ hj)⟩⟩
noncomputable def bt (dg : V → ℕ → ℕ) (c : ℕ → ℕ) (M : Finset Z) (K : Finset ℕ) (r : Z → Lf) : ℤ := ∑ w, ∏ i : M, nv dg c (thr c K (dg w)) (lv 0 (r i))
theorem c1_eq {c : ℕ → ℕ} (hdg : ∀ v, ∀ k < 4, dg v k ≤ c k) (M : Finset Z) (r : Z → Lf) : c1 dg M 0 r = ∑ K ∈ (range 4).powerset, (-1) ^ K.card * (ind (nfl K r) * bt dg c M K r) := by
  unfold c1
  have e : ∀ w, ∑ v : M → V, ind (cov dg M (dg w) 0 r v) = ∑ K ∈ (range 4).powerset, (-1) ^ K.card * (ind (nfl K r) * ∏ i : M, nv dg c (thr c K (dg w)) (lv 0 (r i))) := fun w => by
    refine (fixL M (range 4) (fun k x v => hv dg (dg w) k (lv 0 x) v) (Dk 0) r).trans (sum_congr rfl fun K hK => ?_)
    congr 2
    exact prod_congr rfl fun i _ => nn1 hdg K (mem_powerset.mp hK) (hdg w) _
  simp_rw [e]
  rw [sum_comm]
  refine sum_congr rfl fun K _ => ?_
  unfold bt; rw [mul_sum, mul_sum]
/-- An open level is never hit. -/
theorem nv_op {c : ℕ → ℕ} {K : Finset ℕ} {z : ℕ → ℕ} (hz : ∀ k < 4, z k ≤ c k) {j : ℕ} (hj : j ∈ K) (h4 : j < 4) : nv dg c (thr c K z) j = 0 := by
  unfold nv thr; rw [if_pos ⟨h4, by rw [if_pos hj]; exact hz j h4⟩]
/-- **Second moment.** -/
theorem sq_sem {c : ℕ → ℕ} (hdg : ∀ v, ∀ k < 4, dg v k ≤ c k) (M : Finset Z) (wt : Lf → ℕ) :
    ∑ r : Z → Lf, c1 dg M 0 r ^ 2 * ∏ i, (wt (r i) : ℤ) = ∑ K ∈ (range 4).powerset, ∑ L ∈ (range 4).powerset, (-1) ^ (K.card + L.card) *
      ((∑ w, ∑ y, (∑ k ∈ range 5, nv dg c (thr c K (dg w)) k * nv dg c (thr c L (dg y)) k * SW (fun x => (wt x : ℤ)) 0 k) ^ M.card) *
        ev (Fintype.card Z - M.card) (shP wt 4 (K ∪ L) * aP wt (Dk 0 4))) := by
  have e : ∀ r : Z → Lf, c1 dg M 0 r ^ 2 * ∏ i, (wt (r i) : ℤ) = ∑ K ∈ (range 4).powerset, ∑ L ∈ (range 4).powerset, (-1) ^ (K.card + L.card) *
      ∑ w, ∑ y, ind (nfl (K ∪ L) r) * (∏ i : M, nv dg c (thr c K (dg w)) (lv 0 (r i)) * nv dg c (thr c L (dg y)) (lv 0 (r i))) * ∏ i, (wt (r i) : ℤ) := fun r => by
    rw [pow_two, c1_eq hdg M r, sum_mul_sum, sum_mul]
    refine sum_congr rfl fun K _ => ?_
    rw [sum_mul]
    refine sum_congr rfl fun L _ => ?_
    have q : ∑ w, ∑ y, ind (nfl (K ∪ L) r) * (∏ i : M, nv dg c (thr c K (dg w)) (lv 0 (r i)) * nv dg c (thr c L (dg y)) (lv 0 (r i))) * ∏ i, (wt (r i) : ℤ) =
        ind (nfl (K ∪ L) r) * (bt dg c M K r * bt dg c M L r) * ∏ i, (wt (r i) : ℤ) := by
      unfold bt; rw [sum_mul_sum, mul_sum, sum_mul]
      refine sum_congr rfl fun w _ => ?_
      rw [mul_sum, sum_mul]
      exact sum_congr rfl fun y _ => by rw [prod_mul_distrib]
    rw [q, ← nfl_un, pow_add]; ring
  simp_rw [e]
  rw [sum_comm]
  refine sum_congr rfl fun K hK => ?_
  rw [sum_comm]
  refine sum_congr rfl fun L hL => ?_
  have hK := mem_powerset.mp hK; have hL := mem_powerset.mp hL
  rw [← mul_sum, sum_comm, sum_mul]
  congr 1
  refine sum_congr rfl fun w _ => ?_
  rw [sum_comm, sum_mul]
  refine sum_congr rfl fun y _ => ?_
  refine (own_split M (Dk 0) (K ∪ L) (fun x => (wt x : ℤ)) (fun x => nv dg c (thr c K (dg w)) (lv 0 x) * nv dg c (thr c L (dg y)) (lv 0 x)) fun j hj x hx => ?_).trans ?_
  · rw [mem_Dk.mp hx]
    rcases mem_union.mp hj with h | h
    · rw [nv_op (hdg w) h (mem_range.mp (hK h)), zero_mul]
    · rw [nv_op (hdg y) h (mem_range.mp (hL h)), mul_zero]
  congr 1
  · congr 1
    rw [sum_lv]
    unfold SW
    refine sum_congr rfl fun k _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun x hx => by rw [mem_Dk.mp hx]
  · have hU : K ∪ L ⊆ range 4 := union_subset hK hL
    rw [FG_part (I := range 5) (fun i _ j _ hij => disjoint_left.mpr fun x hx hx' => hij ((mem_Dk.mp hx).symm.trans (mem_Dk.mp hx')))
      (eq_univ_of_forall fun x => mem_biUnion.mpr ⟨lv 0 x, mem_range.mpr (by have := lv_le 0 x; omega), mem_Dk.mpr rfl⟩) (hU.trans (by intro k hk; simp at hk ⊢; omega))]
    refine congrArg (ev _) ?_
    rw [prod_range_succ, if_neg fun h => by have := mem_range.mp (hU h); omega]
    unfold shP; rfl
end
end P512G
/-! # Second moments: the program -/
namespace P512G
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option maxRecDepth 100000
open Finset Polynomial
local notation "vf" => get (0 : ℕ)
/-- Terms of `(x₀ + ... + x_{k-1}) ^ a`: coefficient, exponents. -/
def mulL (k : ℕ) : ℕ → List (List ℕ) := Nat.rec (motive := fun _ => ℕ → List (List ℕ)) (fun a => cond (Nat.beq a 0) [[1]] [])
  (fun _ ih a => fm (fun i => mp (fun r => Nat.mul (ch a i) (get 0 r 0) :: i :: List.tail r) (ih (Nat.sub a i))) (List.range (Nat.succ a))) k
theorem mul_ok (k : ℕ) {a : ℕ} (ha : a < 30) (f : ℕ → ℤ) : (∑ i ∈ range k, f i) ^ a = ((mulL k a).map fun r => (vf r 0 : ℤ) * ∏ i ∈ range k, f i ^ vf r (i + 1)).sum := by
  induction k generalizing a f with
  | zero =>
    change _ = ((cond (Nat.beq a 0) [[1]] []).map _).sum
    rw [cond_beq]
    split_ifs with h
    · rw [h]; simp [get_eq]
    · simp [h]
  | succ k ih =>
    change _ = ((fm (fun i => mp (fun r => Nat.mul (ch a i) (get 0 r 0) :: i :: List.tail r) (mulL k (Nat.sub a i))) (List.range (Nat.succ a))).map _).sum
    rw [fm_eq, flat_sum, sumR, sum_range_succ', add_comm, add_pow]
    refine sum_congr rfl fun m hm => ?_
    have hm := mem_range.mp hm
    rw [ih (by omega) fun i => f (i + 1), mp_eq, List.map_map, ← List.sum_map_mul_left, ← List.sum_map_mul_right, Nat.sub_eq]
    refine congrArg List.sum (List.map_congr_left fun r _ => ?_)
    simp only [Function.comp]
    rw [prod_range_succ']
    have e0 : vf (Nat.mul (ch a m) (vf r 0) :: m :: r.tail) 0 = ch a m * vf r 0 := rfl
    have e1 : vf (Nat.mul (ch a m) (vf r 0) :: m :: r.tail) (0 + 1) = m := rfl
    have e2 : ∀ i, vf (Nat.mul (ch a m) (vf r 0) :: m :: r.tail) (i + 1 + 1) = vf r (i + 1) := fun i => tail_get r i
    simp only [e0, e1, e2]
    rw [ch_eq a ha m (by omega)]
    push_cast; ring
/-- `Π x_k ^ p_k`. -/
def pwL (x : List ℕ) : List ℕ → ℕ := List.rec (motive := fun _ => List ℕ → ℕ) (fun _ => 1) (fun x _ ih p => Nat.mul (Nat.pow x (get 0 p 0)) (ih (List.tail p))) x
theorem pwL_eq (x p : List ℕ) : pwL x p = ∏ k ∈ range x.length, vf x k ^ vf p k := by
  induction x generalizing p with
  | nil => rfl
  | cons y x ih =>
    change y ^ vf p 0 * pwL x p.tail = _
    rw [ih, List.length_cons, prod_range_succ', mul_comm]
    congr 1
    exact prod_congr rfl fun k _ => by rw [tail_get]; rfl
def sI (i : ℕ) : List ℕ := get [] (sbs (List.range 4)) i
/-- Moment `p` of one set of open levels. -/
def bet (G : List (List (List ℕ))) (p : List ℕ) (i : ℕ) : ℕ := cond (Nat.beq (an (fun k => get 0 p k) (sI i) 0) 0) (an (fun g => Nat.mul (get 0 g 0) (pwL (List.tail g) p)) (get [] G i) 0) 0
/-- Sign and union of two sets. -/
def uix (i j : ℕ) : ℕ := Nat.add (Nat.mul 16 (Nat.mod (Nat.add (lnL (sI i)) (lnL (sI j))) 2)) (Nat.lor i j)
def PRg : List (List (List ℕ)) := tab 32 fun u => fm (fun i => fm (fun j => cond (Nat.beq (uix i j) u) [[i, j]] []) (List.range 16)) (List.range 16)
def BEg (G : List (List (List ℕ))) (a : ℕ) : List (List (List ℕ)) := mp (fun r => [r, fL (List.tail r) fun p => tab 16 (bet G p)]) (mulL 5 a)
def prB (b : List ℕ) (l : List (List ℕ)) : ℕ := an (fun ij => Nat.mul (get 0 b (get 0 ij 0)) (get 0 b (get 0 ij 1))) l 0
def DLa (PR be : List (List (List ℕ))) : List (List (List ℕ)) := tab 32 fun u => fm (fun t => fN (Nat.mul (get 0 (get [] t 0) 0) (prB (get [] t 1) (get [] PR u))) fun n => cond (Nat.beq n 0) [] [n :: List.tail (get [] t 0)]) be
/-- Own signatures: `D[a][u]` lists coefficient and exponents. -/
def DLg (A : ℕ) (PR G : List (List (List ℕ))) : T4 := tab A fun a => fL3 (BEg G a) (DLa PR)
def oS (A : ℕ) (S : List ℕ) (D : T4) (u : ℕ) : List ℕ := tab A fun a => an (fun g => Nat.mul (get 0 g 0) (pwL S (List.tail g))) (get [] (get [] D a) u) 0

theorem uix_ok : ∀ i < 16, ∀ j < 16, uix i j < 32 ∧ (sI i).toFinset ∪ (sI j).toFinset = (sI (uix i j % 16)).toFinset ∧ uix i j / 16 = ((sI i).toFinset.card + (sI j).toFinset.card) % 2 := by decide +kernel
theorem sI_ok : ∀ i < 16, (sI i).Nodup ∧ ∀ k ∈ sI i, k < 4 := by decide +kernel
theorem sI_sum (f : Finset ℕ → ℤ) : ∑ K ∈ (range 4).powerset, f K = ∑ i ∈ range 16, f (sI i).toFinset := by
  rw [← List.toFinset_range, ← sbs_use (List.range 4) List.nodup_range (fun s => f s.toFinset) f fun _ _ _ => rfl, map_ix [] (sbs (List.range 4)) (n := 16) (by decide), sumR]; rfl
theorem PR_sum (f : ℕ → ℕ → ℤ) {u : ℕ} (hu : u < 32) : ((get [] PRg u).map fun ij => f (vf ij 0) (vf ij 1)).sum = ∑ i ∈ range 16, ∑ j ∈ range 16, if uix i j = u then f i j else 0 := by
  unfold PRg
  rw [get_tab [] _ hu, fm_eq, flat_sum, sumR]
  refine sum_congr rfl fun i _ => ?_
  rw [fm_eq, flat_sum, sumR]
  refine sum_congr rfl fun j _ => ?_
  rw [cond_beq]
  split_ifs
  · simp [get_eq]
  · rfl
section
attribute [local instance 10] Classical.propDecidable
variable {V : Type} [Fintype V] {dg : V → ℕ → ℕ} {cp : List ℕ} {NT : T4} (h : CdOk dg cp NT)
include h
theorem bet_eq {p : List ℕ} {i : ℕ} (hi : i < 16) : (bet (grT NT cp 1) p i : ℤ) = ∑ w, ∏ k ∈ range 5, nv dg (vf cp) (thr (vf cp) (sI i).toFinset (dg w)) k ^ vf p k := by
  obtain ⟨nd, l4⟩ := sI_ok i hi
  unfold bet
  rw [cond_beq, an_eq, zero_add]
  split_ifs with c
  · have eG : get [] (grT NT cp 1) i = grG NT cp 1 (sI i) := by unfold grT; exact get_mp [] [] _ _ (lt_of_lt_of_eq hi (by decide))
    rw [an_eq, zero_add, eG, Nat.cast_list_sum, List.map_map]
    refine (grG_sum h (tg1 h) l4 nd _ (fun t => ∏ k ∈ range 5, nv dg (vf cp) t k ^ vf p k) ?_ fun n t ht => ?_)
    · intro t t' e
      beta_reduce
      have q : ∀ k, nv dg (vf cp) t k = nv dg (vf cp) t' k := fun k => by
        unfold nv
        have e1 : NN dg (cut (vf cp) t k) = NN dg (cut (vf cp) t' k) := sum_congr rfl fun v _ => ind_iff (forall₂_congr fun j hj => by unfold cut; rw [e j hj])
        rw [e1]
        by_cases hk : k < 4
        · rw [e k hk]
        · rw [if_neg fun h => hk h.1, if_neg fun h => hk h.1]
      simp_rw [q]
    · simp only [Function.comp]
      change ((n * pwL (tab 5 fun p => nvP NT cp t p) p : ℕ) : ℤ) = _
      rw [pwL_eq, show (tab 5 fun p => nvP NT cp t p).length = 5 by simp [tab, mp_eq]]
      push_cast
      congr 1
      exact prod_congr rfl fun k hk => by rw [get_tab 0 _ (mem_range.mp hk), nvP_eq h ht (mem_range.mp hk)]
  · have : ∃ k ∈ sI i, vf p k ≠ 0 := by
      by_contra H
      push Not at H
      exact c (List.sum_eq_zero fun x hx => by obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx; exact H k hk)
    obtain ⟨k, hk, hp⟩ := this
    symm; push_cast
    refine sum_eq_zero fun w _ => prod_eq_zero (mem_range.mpr (by have := l4 k hk; omega : k < 5)) ?_
    rw [nv_op (h.le w) (List.mem_toFinset.mpr hk) (l4 k hk), zero_pow hp]
/-- One sign and union, `a` own signatures. -/
theorem oS_eq {A a : ℕ} (ha : a < A) (hA : A ≤ 30) (S : List ℕ) (hS : S.length = 5) {u : ℕ} (hu : u < 32) :
    (vf (oS A S (DLg A PRg (grT NT cp 1)) u) a : ℤ) = ∑ i ∈ range 16, ∑ j ∈ range 16, if uix i j = u then
      ∑ w, ∑ y, (∑ k ∈ range 5, nv dg (vf cp) (thr (vf cp) (sI i).toFinset (dg w)) k * nv dg (vf cp) (thr (vf cp) (sI j).toFinset (dg y)) k * vf S k) ^ a else 0 := by
  have e1 : ∀ i < 16, ∀ j < 16, ∑ w, ∑ y, (∑ k ∈ range 5, nv dg (vf cp) (thr (vf cp) (sI i).toFinset (dg w)) k * nv dg (vf cp) (thr (vf cp) (sI j).toFinset (dg y)) k * vf S k) ^ a =
      ((mulL 5 a).map fun r => (vf r 0 : ℤ) * (pwL S r.tail : ℤ) * ((bet (grT NT cp 1) r.tail i : ℤ) * bet (grT NT cp 1) r.tail j)).sum := fun i hi j hj => by
    simp_rw [mul_ok 5 (lt_of_lt_of_le ha hA), ← sum_map_comm h]
    refine congrArg List.sum (List.map_congr_left fun r _ => ?_)
    rw [bet_eq h hi, bet_eq h hj, pwL_eq, hS, sum_mul_sum, mul_sum]
    refine sum_congr rfl fun w _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun y _ => ?_
    simp_rw [mul_pow, prod_mul_distrib, tail_get]
    push_cast; ring
  rw [sum_congr rfl fun i hi => sum_congr rfl fun j hj => by rw [e1 i (mem_range.mp hi) j (mem_range.mp hj)]]
  rw [← PR_sum (fun i j => ((mulL 5 a).map fun r => (vf r 0 : ℤ) * (pwL S r.tail : ℤ) * ((bet (grT NT cp 1) r.tail i : ℤ) * bet (grT NT cp 1) r.tail j)).sum) hu]
  have bd : ∀ ij ∈ get [] PRg u, vf ij 0 < 16 ∧ vf ij 1 < 16 := by revert u; decide +kernel
  have l1 : (vf (oS A S (DLg A PRg (grT NT cp 1)) u) a : ℤ) = ((mulL 5 a).map fun r => (vf r 0 : ℤ) * (pwL S r.tail : ℤ) * (prB (tab 16 (bet (grT NT cp 1) r.tail)) (get [] PRg u) : ℤ)).sum := by
    unfold oS DLg
    rw [get_tab 0 _ ha, get_tab [] _ ha, fL3_eq, an_eq, zero_add]
    unfold DLa
    rw [get_tab [] _ hu, fm_eq, Nat.cast_list_sum, List.map_map, flat_sum]
    unfold BEg
    rw [mp_eq, List.map_map]
    refine congrArg List.sum (List.map_congr_left fun r _ => ?_)
    simp only [Function.comp, fN_eq, cond_beq, fL_eq]
    change (List.map _ (if vf r 0 * prB (tab 16 (bet (grT NT cp 1) r.tail)) (get [] PRg u) = 0 then [] else [vf r 0 * prB (tab 16 (bet (grT NT cp 1) r.tail)) (get [] PRg u) :: r.tail])).sum = _
    split_ifs with c
    · have c : ((vf r 0 * prB (tab 16 (bet (grT NT cp 1) r.tail)) (get [] PRg u) : ℕ) : ℤ) = 0 := by rw [c]; rfl
      push_cast at c
      rw [mul_right_comm, c, zero_mul]; rfl
    · rw [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      change ((vf r 0 * prB (tab 16 (bet (grT NT cp 1) r.tail)) (get [] PRg u) * pwL S r.tail : ℕ) : ℤ) = _
      push_cast; ring
  rw [l1]
  generalize get [] PRg u = L at bd
  clear l1 e1
  induction L with
  | nil => simp [prB, an]
  | cons ij L ih =>
    obtain ⟨b1, b2⟩ := bd ij List.mem_cons_self
    rw [List.map_cons, List.sum_cons, ← ih fun x hx => bd x (List.mem_cons_of_mem _ hx), ← List.sum_map_add]
    refine congrArg List.sum (List.map_congr_left fun r _ => ?_)
    unfold prB
    rw [an_eq, an_eq, List.map_cons, List.sum_cons, get_tab 0 _ b1, get_tab 0 _ b2, Nat.mul_eq]
    push_cast; ring
end
end P512G
/-! # Second moments: rows and the law -/
namespace P512G
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option maxRecDepth 100000
open Finset Polynomial
local notation "vf" => get (0 : ℕ)
/-- Level `d` without the marked leaf (weight 0): all other leaves drawn. -/
def uE (n : ℕ) (U : List ℕ) (d : ℕ) : List ℕ := prL n (mp (fun x => fN (get 0 U x) fun w => cond (Nat.beq w 0) (onL n) (u1 n w)) (dkL 0 d))
def olv (d : ℕ) : List ℕ := fm (fun k => cond (Nat.beq k d) [] [k]) (List.range 4)
/-- Levels except `d`. -/
def rL (n : ℕ) (U : List ℕ) (d : ℕ) (As : List ℕ) : List ℕ := prL n (mp (fun k => cL n U As 0 k) (olv d))
def kyS (A n : ℕ) (W U : List ℕ) (d : ℕ) (D : T4) : List (List (List ℕ)) := fL (swL W 0) fun S => fL (aL n U 0 d) fun a' => fL (uE n U d) fun u' => fL (sbL n a' u') fun v' =>
  fm (fun i => fL (sI i) fun As => fL (rL n U d As) fun R => fm (fun s => fL (oS A S D (Nat.add (Nat.mul 16 s) i)) fun o =>
    cond (memb As d) [kyC s 0 o (bcP n R v'), kyC s 1 o (bcP n R u')] [kyC s 0 o (bcP n R a')]) (List.range 2)) (List.range 16)

section
attribute [local instance 10] Classical.propDecidable
theorem rix (f : ℕ → ℤ) : ∑ i ∈ range 16, ∑ s ∈ range 2, f (16 * s + i) = ∑ u ∈ range 32, f u := by
  rw [sum_comm, sum_range_succ, sum_range_one, show (32 : ℕ) = 16 + 16 from rfl, sum_range_add]
  simp only [Nat.mul_zero, Nat.zero_add, Nat.mul_one]
theorem rixG (O E : ℕ → ℤ) : ∑ i ∈ range 16, ∑ s ∈ range 2, (-1) ^ s * (O (16 * s + i) * E i) = ∑ u ∈ range 32, (-1) ^ (u / 16) * (O u * E (u % 16)) := by
  rw [← rix fun u => (-1) ^ (u / 16) * (O u * E (u % 16))]
  refine sum_congr rfl fun i hi => sum_congr rfl fun s _ => ?_
  have hi := mem_range.mp hi
  rw [show (16 * s + i) / 16 = s by omega, show (16 * s + i) % 16 = i by omega]
theorem olv_ok : ∀ d < 4, (olv d).Nodup ∧ (olv d).toFinset = (range 4).erase d := by decide +kernel
theorem kw_ev {n : ℕ} {ms F : List ℕ} {P : ℤ[X]} {c : ℕ} (h : HP n F P) {b : ℕ} (hb : b < n) (a s : ℕ) (o : List ℕ) :
    (-1 : ℤ) ^ get 0 (get [] (kyC s c o F) 0) 0 * kw ms a b (kyC s c o F) = (-1) ^ s * (get 0 o a * ev b (P * X ^ get 0 ms c)) := by
  rw [kw_C, ev_mul]
  congr 2
  exact sum_congr rfl fun k hk => by have := h k (by have := mem_range.mp hk; omega); beta_reduce at this; rw [this, ev_X]
variable {W U : List ℕ} {e : Lf} (he : e ≠ 0) (hU : ∀ x : Lf, x ≠ 0 → x ≠ e → wf U x = wf W x) (Ue : wf U e = 0) (pU : ∀ x : Lf, x ≠ 0 → x ≠ e → wf U x ≠ 0)
/-- All leaves of level `d` except `e` drawn. -/
noncomputable def uQ (U : List ℕ) (e : Lf) : ℤ[X] := uP (wf U) ((Dk 0 (lv 0 e)).erase e)
include he hU Ue pU
theorem D_ne {x : Lf} (hx : x ∈ Dk 0 (lv 0 e)) : x ≠ 0 := fun c => by
  have h1 := mem_Dk.mp hx; have := d_lt e he
  rw [c] at h1; have h2 : lv 0 0 = 4 := rfl
  omega
theorem HP_uE {n : ℕ} (hn : n ≤ 30) : HP n (uE n U (lv 0 e)) (uQ U e) := by
  have hd := d_lt e he
  have eq : uQ U e = ((dkL 0 (lv 0 e)).map fun x => (fun w => if w = 0 then (1 : ℤ[X]) else X ^ w - 1) (vf U x)).prod := by
    refine Eq.trans ?_ (dk_fold U 0 (by omega) fun w => if w = 0 then (1 : ℤ[X]) else X ^ w - 1).symm
    unfold uQ uP
    rw [← mul_prod_erase _ _ (mem_Dk.mpr rfl : e ∈ Dk 0 (lv 0 e)), if_pos Ue, one_mul]
    exact prod_congr rfl fun x hx => by rw [if_neg (pU x (D_ne he hU Ue pU (mem_of_mem_erase hx)) (ne_of_mem_erase hx))]
  rw [eq]; unfold uE
  rw [mp_eq]
  refine HP_pr hn _ _ _ fun x _ => ?_
  rw [fN_eq, cond_beq]
  beta_reduce
  split_ifs with c
  · exact HP_on n
  · exact Hd_tab fun m _ => by rw [cond_beq, map_sub, ev_X, ev_one]; split_ifs with h <;> simp [h]
theorem aP_e : aP (wf U) (Dk 0 (lv 0 e)) = aP (wf U) ((Dk 0 (lv 0 e)).erase e) := by
  unfold aP; rw [← mul_prod_erase _ _ (mem_Dk.mpr rfl : e ∈ Dk 0 (lv 0 e)), Ue, pow_zero, one_mul]
theorem HP_vE {n : ℕ} (hn : n ≤ 30) : HP n (sbL n (aL n U 0 (lv 0 e)) (uE n U (lv 0 e))) (aP (wf U) (Dk 0 (lv 0 e)) - uQ U e) := by
  have hd := d_lt e he
  have h1 : HP n (aL n U 0 (lv 0 e)) (aP (wf U) (Dk 0 (lv 0 e))) := HP_a hn U 0 (by omega)
  have h2 := HP_uE he hU Ue pU hn
  unfold sbL; rw [fL_eq, fL_eq]
  refine Hd_tab fun m hm => ?_
  have a := h1 m hm; have b := h2 m hm
  beta_reduce at a b
  have c := (ev_u_le (wf U) ((Dk 0 (lv 0 e)).erase e) m).2
  rw [map_sub, ← a, ← b, Nat.sub_eq]
  rw [← aP_e he hU Ue pU, ← a] at c
  change ev m (uQ U e) ≤ _ at c
  rw [← b] at c
  omega
/-- The levels except `d`. -/
noncomputable def rQ (U : List ℕ) (d : ℕ) (K : Finset ℕ) : ℤ[X] := ∏ k ∈ (range 4).erase d, if k ∈ K then aP (wf U) (Dk 0 k) - uP (wf U) (Dk 0 k) else aP (wf U) (Dk 0 k)
omit he hU Ue pU in
theorem HP_r {n : ℕ} (hn : n ≤ 30) {d : ℕ} (hd : d < 4) (As : List ℕ) : HP n (rL n U d As) (rQ U d As.toFinset) := by
  obtain ⟨h1, h2⟩ := olv_ok d hd
  unfold rL rQ
  rw [← h2, List.prod_toFinset _ h1, mp_eq]
  refine HP_pr hn _ _ _ fun k hk => HP_c hn U As 0 ?_
  have := List.mem_toFinset.mpr hk
  rw [h2] at this
  have := mem_range.mp (mem_of_mem_erase this); omega
theorem sh_e (K : Finset ℕ) : shP (wf W) 4 K * aP (wf W) (Dk 0 4) = if lv 0 e ∈ K then rQ U (lv 0 e) K * (aP (wf U) (Dk 0 (lv 0 e)) - uQ U e) * X ^ (wf W 0 + wf W e) + rQ U (lv 0 e) K * uQ U e * X ^ wf W 0
    else rQ U (lv 0 e) K * aP (wf U) (Dk 0 (lv 0 e)) * X ^ (wf W 0 + wf W e) := by
  have hd := d_lt e he
  have r : rQ U (lv 0 e) K = ∏ k ∈ (range 4).erase (lv 0 e), if k ∈ K then aP (wf W) (Dk 0 k) - uP (wf W) (Dk 0 k) else aP (wf W) (Dk 0 k) := by
    unfold rQ
    refine prod_congr rfl fun k hk => ?_
    have k4 := mem_range.mp (mem_of_mem_erase hk)
    obtain ⟨a, b⟩ := ap_out he hU (l := 0) (k := k) (by have : lv 0 0 = 4 := rfl; omega) (ne_of_mem_erase hk).symm
    rw [a, b]
  have w : ∀ x ∈ (Dk 0 (lv 0 e)).erase e, wf U x = wf W x := fun x hx => hU x (D_ne he hU Ue pU (mem_of_mem_erase hx)) (ne_of_mem_erase hx)
  have a1 : aP (wf W) (Dk 0 (lv 0 e)) = X ^ wf W e * aP (wf U) (Dk 0 (lv 0 e)) := by
    rw [aP_e he hU Ue pU]; unfold aP; rw [← mul_prod_erase _ _ (mem_Dk.mpr rfl : e ∈ Dk 0 (lv 0 e))]
    congr 1; exact prod_congr rfl fun x hx => by rw [w x hx]
  have a2 : uP (wf W) (Dk 0 (lv 0 e)) = (X ^ wf W e - 1) * uQ U e := by
    unfold uQ uP; rw [← mul_prod_erase _ _ (mem_Dk.mpr rfl : e ∈ Dk 0 (lv 0 e))]
    congr 1; exact prod_congr rfl fun x hx => by rw [w x hx]
  have a3 : aP (wf W) (Dk 0 4) = X ^ wf W 0 := by rw [lf4, aP, prod_singleton]
  unfold shP
  rw [← mul_prod_erase _ _ (mem_range.mpr hd), ← r, a1, a2, a3, pow_add]
  split_ifs <;> ring
variable {V : Type} [Fintype V] {dg : V → ℕ → ℕ} {cp : List ℕ} {NT : T4} (h : CdOk dg cp NT)
omit he hU Ue pU in
theorem kyS_sg (A n : ℕ) (W U : List ℕ) (d e : ℕ) (D : T4) : ∀ r ∈ kyS A n W U d D, get 0 (get [] r 0) 0 < 2 ∧ get 0 (get [] r 0) 1 < (msW W e).length := by
  intro r hr
  unfold kyS at hr
  simp only [fL_eq, fm_eq, List.mem_flatMap] at hr
  obtain ⟨i, -, s, -, hr⟩ := hr
  have q : ∀ s c o F, c < 2 → r = kyC s c o F → get 0 (get [] r 0) 0 < 2 ∧ get 0 (get [] r 0) 1 < (msW W e).length := fun s c o F hc e => by
    rw [e]; exact ⟨Nat.mod_lt _ (by norm_num), lt_of_lt_of_le hc (by simp [msW])⟩
  cases c : memb (sI i) d <;> rw [c] at hr
  · exact q _ _ _ _ (by norm_num) (List.mem_singleton.mp hr)
  · rcases List.mem_cons.mp hr with hr | hr
    · exact q _ _ _ _ (by norm_num) hr
    · exact q _ _ _ _ (by norm_num) (List.mem_singleton.mp hr)
include h
/-- **Second moment: the row program.** -/
theorem rowS_ok {A n : ℕ} (hA : A ≤ 30) (hn : n ≤ 30) {Z : Type} [Fintype Z] [DecidableEq Z] (M : Finset Z) (ha : M.card < A) (hb : Fintype.card Z - M.card < n) {n' : ℕ} (hn' : n' ≤ n) (hb' : Fintype.card Z - M.card < n') :
    ((get 0 (rowT n' M.card (msW W e.val) (kyS A n W U (lv 0 e) (DLg A PRg (grT NT cp 1)))) (Fintype.card Z - M.card) : ℕ) : ℤ) = ∑ r : Z → Lf, c1 dg M 0 r ^ 2 * ∏ i, (wf W (r i) : ℤ) := by
  have hd := d_lt e he
  generalize hB : Fintype.card Z - M.card = b at *
  have e1 : ((kyS A n W U (lv 0 e) (DLg A PRg (grT NT cp 1))).map fun r => (-1 : ℤ) ^ get 0 (get [] r 0) 0 * kw (msW W e.val) M.card b r).sum = ∑ r : Z → Lf, c1 dg M 0 r ^ 2 * ∏ i, (wf W (r i) : ℤ) := by
    unfold kyS
    simp only [fL_eq]
    rw [fm_eq, flat_sum, sumR]
    have t : ∀ i < 16, (List.map (fun r => (-1 : ℤ) ^ get 0 (get [] r 0) 0 * kw (msW W e.val) M.card b r) (fm (fun s => cond (memb (sI i) (lv 0 e))
          [kyC s 0 (oS A (swL W 0) (DLg A PRg (grT NT cp 1)) (Nat.add (Nat.mul 16 s) i)) (bcP n (rL n U (lv 0 e) (sI i)) (sbL n (aL n U 0 (lv 0 e)) (uE n U (lv 0 e)))), kyC s 1 (oS A (swL W 0) (DLg A PRg (grT NT cp 1)) (Nat.add (Nat.mul 16 s) i)) (bcP n (rL n U (lv 0 e) (sI i)) (uE n U (lv 0 e)))]
          [kyC s 0 (oS A (swL W 0) (DLg A PRg (grT NT cp 1)) (Nat.add (Nat.mul 16 s) i)) (bcP n (rL n U (lv 0 e) (sI i)) (aL n U 0 (lv 0 e)))]) (List.range 2))).sum =
        ∑ s ∈ range 2, (-1) ^ s * (vf (oS A (swL W 0) (DLg A PRg (grT NT cp 1)) (16 * s + i)) M.card * ev b (shP (wf W) 4 (sI i).toFinset * aP (wf W) (Dk 0 4))) := fun i hi => by
      have bc : ∀ {F : List ℕ} {P : ℤ[X]}, HP n F P → HP n (bcP n (rL n U (lv 0 e) (sI i)) F) (rQ U (lv 0 e) (sI i).toFinset * P) := fun hF => by
        have := Hd_bc hn (HP_r (U := U) hn hd (sI i)) hF; rw [bcZ_ev] at this; exact this
      have ap : HP n (aL n U 0 (lv 0 e)) (aP (wf U) (Dk 0 (lv 0 e))) := HP_a hn U 0 (by omega)
      rw [fm_eq, flat_sum, sumR]
      refine sum_congr rfl fun s _ => ?_
      rw [sh_e he hU Ue pU]
      by_cases c : lv 0 e ∈ sI i
      · rw [(memb_iff _ _).mpr c, if_pos (List.mem_toFinset.mpr c)]
        change (List.map _ [_, _]).sum = _
        rw [List.map_cons, List.map_cons, List.map_nil, List.sum_cons, List.sum_cons, List.sum_nil, add_zero, kw_ev (bc (HP_vE he hU Ue pU hn)) hb, kw_ev (bc (HP_uE he hU Ue pU hn)) hb, map_add, mul_add, mul_add]; rfl
      · rw [Bool.eq_false_iff.mpr fun h => c ((memb_iff _ _).mp h), if_neg fun h => c (List.mem_toFinset.mp h)]
        change (List.map _ [_]).sum = _
        rw [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, kw_ev (bc ap) hb]; rfl
    rw [sum_congr rfl fun i hi => t i (mem_range.mp hi), sq_sem (c := vf cp) h.le M (wf W), hB, sI_sum]
    have r1 := rixG (fun u => (vf (oS A (swL W 0) (DLg A PRg (grT NT cp 1)) u) M.card : ℤ)) fun i => ev b (shP (wf W) 4 (sI i).toFinset * aP (wf W) (Dk 0 4))
    beta_reduce at r1
    rw [r1]
    have r2 : ∀ u ∈ range 32, (-1 : ℤ) ^ (u / 16) * (vf (oS A (swL W 0) (DLg A PRg (grT NT cp 1)) u) M.card * ev b (shP (wf W) 4 (sI (u % 16)).toFinset * aP (wf W) (Dk 0 4))) =
        ∑ i ∈ range 16, ∑ j ∈ range 16, if uix i j = u then (-1 : ℤ) ^ (u / 16) * ((∑ w, ∑ y, (∑ k ∈ range 5, nv dg (vf cp) (thr (vf cp) (sI i).toFinset (dg w)) k * nv dg (vf cp) (thr (vf cp) (sI j).toFinset (dg y)) k * vf (swL W 0) k) ^ M.card) *
          ev b (shP (wf W) 4 (sI (u % 16)).toFinset * aP (wf W) (Dk 0 4))) else 0 := fun u hu => by
      rw [oS_eq h ha hA (swL W 0) (by simp [swL, tab, mp_eq]) (mem_range.mp hu), sum_mul, mul_sum]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_mul, mul_sum]
      refine sum_congr rfl fun j _ => ?_
      split_ifs
      · rfl
      · rw [zero_mul, mul_zero]
    rw [sum_congr rfl r2, sum_comm]
    refine sum_congr rfl fun i hi => ?_
    rw [sum_comm, sI_sum]
    refine sum_congr rfl fun j hj => ?_
    obtain ⟨u1, u2, u3⟩ := uix_ok i (mem_range.mp hi) j (mem_range.mp hj)
    rw [sum_ite_eq, if_pos (mem_range.mpr u1), u3, ← neg_one_pow_eq_pow_mod_two, u2]
    congr 2
    refine sum_congr rfl fun w _ => sum_congr rfl fun y _ => ?_
    congr 1
    exact sum_congr rfl fun k _ => by have := congrFun (swL_eq W 0) k; beta_reduce at this; rw [← this]; rfl
  rw [row_get n' M.card _ _ (kyS_sg A n W U (lv 0 e) e.val _) _ hb' ?_, e1]
  rw [e1]; exact sum_nonneg fun r _ => mul_nonneg (by positivity) (prod_nonneg fun i _ => by positivity)
omit h he hU Ue pU in
theorem c1_nonneg {Z : Type} [Fintype Z] [DecidableEq Z] (M : Finset Z) (l : Lf) (r : Z → Lf) : 0 ≤ c1 dg M l r := sum_nonneg fun _ _ => sum_nonneg fun _ _ => ind_nonneg _
omit h he hU Ue pU in
theorem c1_le {Z : Type} [Fintype Z] [DecidableEq Z] (M : Finset Z) (l : Lf) (r : Z → Lf) : c1 dg M l r ≤ (Fintype.card V : ℤ) ^ (M.card + 1) :=
  calc _ ≤ ∑ w : V, ∑ v : M → V, (1 : ℤ) := sum_le_sum fun _ _ => sum_le_sum fun _ _ => ind_le1 _
    _ = _ := by simp only [sum_const, card_univ, nsmul_eq_mul, mul_one, Fintype.card_fun, Fintype.card_coe]; push_cast; ring
end
/-- Second moment, one target leaf 0, marked leaves 0 and `e`. -/
def chS (A n q c B P Q : ℕ) (W : List ℕ) (e d : ℕ) (D : T4) (T : List (List ℕ)) : Bool := fN (Nat.pow B 29) fun R => fN (Nat.pow P 29) fun S => fL (mk W e R B) fun W' => fL (mk W e 0 0) fun U =>
  cond (cond (al (fun x => Nat.ble 1 (get 0 W x)) (List.range 16)) (ok0 (Nat.mul 2 A) c q B e W) false) (cond (fL3 (kyS A n W' U d D) fun K => fL (msW W' e) fun ms => al (fun a => fL (rowT (cc n q a) a ms K) fun l => al (fun b => fN (Nat.mul (Nat.pow c (Nat.add (Nat.mul 2 a) 2)) (Nat.pow 16384 (Nat.add a b))) fun D => fN (get 0 l b) fun N =>
    ck2 B P D R S (Nat.add a b) Q N (get 0 (get [] T a) b)) (cols n q a)) (List.range A))
    (al (fun s => fN (Nat.pow 16384 s) fun D => fN (Nat.pow (sm W') s) fun N => ck2 B P D R S s Q N (get 0 (get [] T A) s)) (List.range (Nat.succ q))) false) false
def gnS (A n q c B P Q : ℕ) (W : List ℕ) (e d : ℕ) (D : T4) : List (List ℕ) :=
  let R := B ^ 29; let S := P ^ 29; let W' := mk W e R B; let K := kyS A n W' (mk W e 0 0) d D; let ms := msW W' e
  ((List.range A).map fun a => let l := rowT (cc n q a) a ms K; (cols n q a).map fun b => pk2 B P (c ^ (2 * a + 2) * 16384 ^ (a + b)) R S (a + b + 1) Q (get 0 l b)) ++ [(List.range (q + 1)).map fun s => pk2 B P (16384 ^ s) R S (s + 1) Q (sm W' ^ s)]
section
attribute [local instance 10] Classical.propDecidable
variable {V : Type} [Fintype V] {dg : V → ℕ → ℕ} {cp : List ℕ} {NT : T4} (h : CdOk dg cp NT)
include h
/-- **Second moment**: a table that passes the check bounds the sum. -/
theorem law3 {A n q B P Q d : ℕ} {W : List ℕ} {T : List (List ℕ)} {D : T4} {e : Lf} (he : e ≠ 0) (hd : lv 0 e = d) (hG : DLg A PRg (grT NT cp 1) = D) (hA : A ≤ 30) (hn : n ≤ 30) (hq : q < 29)
    (ck : chS A n q (Fintype.card V) B P Q W e.val d D T = true) {Z : Type} [Fintype Z] [DecidableEq Z] (M : Finset Z) (hs : Fintype.card Z ≤ q) (hb : M.card < A → Fintype.card Z - M.card < n) {x z : ℕ} (hx : x + z ≤ Fintype.card Z) :
    (∑ r : Z → Lf, if ht 0 r = x ∧ ht e r = z then c1 dg M 0 r ^ 2 * ∏ i, (wf W (r i) : ℤ) else 0) * Q ≤ rd A P T M.card (Fintype.card Z - M.card) (29 * x + z) * ((Fintype.card V : ℤ) ^ (2 * M.card + 2) * 16384 ^ Fintype.card Z) := by
  subst hd; subst hG
  have Ms : M.card ≤ Fintype.card Z := card_le_univ M
  have n0 : ∀ r : Z → Lf, 0 ≤ c1 dg M 0 r ^ 2 := fun r => by positivity
  have le : ∀ r : Z → Lf, c1 dg M 0 r ^ 2 ≤ (Fintype.card V : ℤ) ^ (2 * M.card + 2) := fun r => by
    rw [show 2 * M.card + 2 = (M.card + 1) * 2 by ring, pow_mul]; exact pow_le_pow_left₀ (c1_nonneg M 0 r) (c1_le M 0 r) 2
  unfold chS at ck
  rw [fN_eq, fN_eq, fL_eq, fL_eq] at ck
  obtain ⟨c0, ck⟩ := cnd ck
  obtain ⟨p0, c0⟩ := cnd c0
  obtain ⟨w0, w1, c0⟩ := ok0_w c0
  obtain ⟨c1', c2⟩ := cnd ck
  by_cases c : M.card < A
  · rw [fL3_eq, fL_eq] at c1'
    have c3 := al_ok c1' M.card (List.mem_range.mpr c)
    rw [fL_eq] at c3
    have c3 := al_ok c3 (Fintype.card Z - M.card) (cols_mem (hb c) (by omega))
    rw [fN_eq, fN_eq] at c3
    obtain ⟨d1, d2⟩ := cc_ok (hb c) (show M.card + (Fintype.card Z - M.card) ≤ q by omega)
    have wU : ∀ Y V' : ℕ, ∀ x : Lf, wf (mk W e.val Y V') x = if x = 0 then Y else if x = e then V' else wf W x := fun Y V' x => by
      unfold wf mk; rw [get_tab 0 _ x.2, cond_beq, cond_beq]
      exact if_congr (by rw [Fin.ext_iff]; rfl) rfl (if_congr (by rw [Fin.ext_iff]) rfl rfl)
    have t := rowS_ok (W := mk W e.val (Nat.pow B 29) B) (U := mk W e.val 0 0) he (fun x h0 h1 => by rw [wU, wU, if_neg h0, if_neg h1, if_neg h0, if_neg h1])
      (by rw [wU, if_neg he, if_pos rfl]) (fun x h0 h1 => by rw [wU, if_neg h0, if_neg h1]; have := Nat.le_of_ble_eq_true (al_ok p0 x.val (List.mem_range.mpr x.2)); unfold wf; omega) h hA hn M c (hb c) d2 d1
    generalize get 0 (rowT (cc n q M.card) M.card (msW (mk W e.val (Nat.pow B 29) B) e.val) (kyS A n (mk W e.val (Nat.pow B 29) B) (mk W e.val 0 0) (lv 0 e) (DLg A PRg (grT NT cp 1)))) (Fintype.card Z - M.card) = N at t c3
    have ms : Nat.add M.card (Fintype.card Z - M.card) = Fintype.card Z := by simp only [Nat.add_eq]; omega
    rw [ms] at c3
    have k := ck2_ok (by omega) c3 x z hx
    have g : ∀ r : Z → Lf, (((c1 dg M 0 r ^ 2).toNat : ℕ) : ℤ) = c1 dg M 0 r ^ 2 := fun r => Int.toNat_of_nonneg (n0 r)
    rw [mul_comm Q, ← mul_assoc, slot2 W he w0 w1 (G := Fintype.card V ^ (2 * M.card + 2)) (fun r => (c1 dg M 0 r ^ 2).toNat) (fun r => by have := le r; zify; rw [g]; exact this)
      (ok0_ok c0 (Nat.pow_le_pow_right (Nat.le_of_ble_eq_true (cnd (cnd c0).2).1) (by simp only [Nat.mul_eq]; omega)) hs) (by omega) (by zify; rw [t]; exact sum_congr rfl fun r _ => by rw [g]; push_cast; rfl) (by omega)] at k
    unfold rd; rw [if_pos c]
    have k : ((_ : ℕ) : ℤ) ≤ ((_ : ℕ) : ℤ) := Int.ofNat_le.mpr k
    refine Eq.trans_le ?_ (k.trans_eq ?_)
    · push_cast; congr 1; exact sum_congr rfl fun r _ => by split_ifs; exacts [by rw [g], rfl]
    · simp only [Nat.mul_eq, Nat.pow_eq, Nat.add_eq]; push_cast; rfl
  · have c3 := al_ok c2 (Fintype.card Z) (List.mem_range.mpr (by omega))
    rw [fN_eq, fN_eq] at c3
    have k := ck2_ok (by omega) c3 x z hx
    rw [mul_comm Q, ← mul_assoc, slot2 W he w0 w1 (G := 1) (fun _ => 1) (fun _ => le_rfl) (ok0_ok c0 (Nat.one_le_pow _ _ (Nat.le_of_ble_eq_true (cnd (cnd c0).2).1)) hs) (by omega)
      (by simp only [Nat.pow_eq]; rw [← all_sum]; exact sum_congr rfl fun r _ => (one_mul _).symm) (by omega)] at k
    unfold rd; rw [if_neg c, Nat.add_sub_cancel' Ms]
    have k : ((_ : ℕ) : ℤ) ≤ ((_ : ℕ) : ℤ) := Int.ofNat_le.mpr k
    push_cast at k
    have l : (∑ r : Z → Lf, if ht 0 r = x ∧ ht e r = z then c1 dg M 0 r ^ 2 * ∏ i, (wf W (r i) : ℤ) else 0) ≤ (Fintype.card V : ℤ) ^ (2 * M.card + 2) * ∑ r : Z → Lf, if ht 0 r = x ∧ ht e r = z then 1 * ∏ i, (wf W (r i) : ℤ) else 0 := by
      rw [mul_sum]
      refine sum_le_sum fun r _ => ?_
      split_ifs
      · rw [one_mul]; exact mul_le_mul_of_nonneg_right (le r) (prod_nonneg fun i _ => by positivity)
      · simp
    calc _ ≤ _ := mul_le_mul_of_nonneg_right l (by positivity)
      _ = (Fintype.card V : ℤ) ^ (2 * M.card + 2) * ((∑ r : Z → Lf, if ht 0 r = x ∧ ht e r = z then 1 * ∏ i, (wf W (r i) : ℤ) else 0) * Q) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left k (by positivity)
      _ = _ := by simp only [Nat.pow_eq]; push_cast; ring
end
end P512G
/-! # Two owners of one group, one target leaf: the sum -/
namespace P512G
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option maxRecDepth 100000
open Finset
section
attribute [local instance 10] Classical.propDecidable
variable {V : Type} [Fintype V] {dg : V → ℕ → ℕ} {Z : Type} [Fintype Z] [DecidableEq Z]
/-- No signature at a leaf of `B`. -/
def av (B : Finset Lf) (r : Z → Lf) : Prop := ∀ i, r i ∉ B
/-- Leaf sets of a level: nonempty if the level must stay incomplete, else only the empty one. -/
noncomputable def PB (U : Finset ℕ) (j : ℕ) : Finset (Finset Lf) := if j ∈ U then (Dk 0 j).powerset.erase ∅ else {∅}
noncomputable def sgB (U : Finset ℕ) (j : ℕ) (B : Finset Lf) : ℤ := if j ∈ U then (-1) ^ (B.card + 1) else 1
theorem av_e (r : Z → Lf) : ind (av ∅ r) = 1 := ind_t fun i => notMem_empty _
theorem ful_sum (D : Finset Lf) (r : Z → Lf) : ind (¬∀ x ∈ D, ∃ i, r i = x) = ∑ B ∈ D.powerset.erase ∅, (-1) ^ (B.card + 1) * ind (av B r) := by
  have h1 : ind (∀ x ∈ D, ∃ i, r i = x) = ∏ x ∈ D, (1 - ind (∀ i, r i ≠ x)) := by
    by_cases h : ∀ x ∈ D, ∃ i, r i = x
    · rw [ind_t h]; symm
      exact prod_eq_one fun x hx => by obtain ⟨i, hi⟩ := h x hx; rw [ind_f fun H => H i hi, sub_zero]
    · rw [ind_f h]; push Not at h; obtain ⟨x, hx, H⟩ := h
      exact (prod_eq_zero hx (by rw [ind_t H, sub_self])).symm
  have h2 : ∏ x ∈ D, (1 - ind (∀ i, r i ≠ x)) = ∑ B ∈ D.powerset, (-1) ^ B.card * ind (av B r) := by
    rw [prod_congr rfl fun x _ => (neg_add_eq_sub (ind (∀ i, r i ≠ x)) 1).symm, prod_add_one]
    refine sum_congr rfl fun B _ => ?_
    rw [prod_neg]
    congr 1
    by_cases h : av B r
    · rw [ind_t h]; exact prod_eq_one fun x hx => ind_t fun i hi => h i (hi ▸ hx)
    · rw [ind_f h]; unfold av at h; push Not at h; obtain ⟨i, hi⟩ := h
      exact prod_eq_zero hi (ind_f fun H => H i rfl)
  have h3 : ind (¬∀ x ∈ D, ∃ i, r i = x) = 1 - ind (∀ x ∈ D, ∃ i, r i = x) := by
    by_cases h : ∀ x ∈ D, ∃ i, r i = x
    · rw [ind_t h, ind_f fun H => H h]; rfl
    · rw [ind_f h, ind_t h]; rfl
  rw [h3, h1, h2, ← add_sum_erase _ _ (empty_mem_powerset D), av_e, card_empty, pow_zero, mul_one, sub_add_cancel_left, ← sum_neg_distrib]
  exact sum_congr rfl fun B _ => by rw [pow_succ]; ring
theorem lvl_sum (U : Finset ℕ) (j : ℕ) (r : Z → Lf) : (if j ∈ U then ind (¬∀ x ∈ Dk 0 j, ∃ i, r i = x) else 1) = ∑ B ∈ PB U j, sgB U j B * ind (av B r) := by
  unfold PB sgB
  split_ifs with h
  · exact ful_sum _ r
  · rw [sum_singleton, one_mul, av_e]
/-- All levels that must stay incomplete, by avoided leaf sets. -/
theorem nfl_sum {U : Finset ℕ} (hU : U ⊆ range 4) (r : Z → Lf) : ind (nfl U r) = ∑ B0 ∈ PB U 0, ∑ B1 ∈ PB U 1, ∑ B2 ∈ PB U 2, ∑ B3 ∈ PB U 3, sgB U 0 B0 * sgB U 1 B1 * sgB U 2 B2 * sgB U 3 B3 * ind (av (B0 ∪ B1 ∪ B2 ∪ B3) r) := by
  have e : ind (nfl U r) = ∏ j ∈ range 4, if j ∈ U then ind (¬∀ x ∈ Dk 0 j, ∃ i, r i = x) else 1 := by
    by_cases h : nfl U r
    · rw [ind_t h]; symm
      exact prod_eq_one fun j _ => by split_ifs with c; exacts [ind_t (h j c), rfl]
    · rw [ind_f h]; unfold nfl at h; push Not at h; obtain ⟨j, hj, H⟩ := h
      exact (prod_eq_zero (hU hj) (by rw [if_pos hj]; exact ind_f fun h' => h' H)).symm
  rw [e]
  simp only [prod_range_succ, prod_range_zero, one_mul, lvl_sum]
  rw [sum_mul_sum, sum_mul, sum_mul]
  refine sum_congr rfl fun B0 _ => ?_
  rw [sum_mul, sum_mul]
  refine sum_congr rfl fun B1 _ => ?_
  rw [mul_assoc, sum_mul_sum, mul_sum]
  refine sum_congr rfl fun B2 _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun B3 _ => ?_
  have a : ind (av (B0 ∪ B1 ∪ B2 ∪ B3) r) = ind (av B0 r) * ind (av B1 r) * ind (av B2 r) * ind (av B3 r) := by
    rw [← ind_and, ← ind_and, ← ind_and]
    unfold av
    exact ind_iff ⟨fun H => ⟨⟨⟨fun i h => H i (by simp [h]), fun i h => H i (by simp [h])⟩, fun i h => H i (by simp [h])⟩, fun i h => H i (by simp [h])⟩, fun H i h => by
      simp only [mem_union] at h
      rcases h with ((h | h) | h) | h
      exacts [H.1.1.1 i h, H.1.1.2 i h, H.1.2 i h, H.2 i h]⟩
  rw [a]; ring
/-- Independent signatures that avoid `B`. -/
theorem av_sum (B : Finset Lf) (f : Z → Lf → ℤ) : ∑ r : Z → Lf, ind (av B r) * ∏ i, f i (r i) = ∏ i, ∑ x ∈ Bᶜ, f i x := by
  have e : ∀ i, ∑ x ∈ Bᶜ, f i x = ∑ x, ind (x ∉ B) * f i x := fun i => by
    rw [← sum_subset (subset_univ Bᶜ) fun x _ hx => by rw [ind_f fun h => hx (mem_compl.mpr h), zero_mul]]
    exact sum_congr rfl fun x hx => by rw [ind_t (mem_compl.mp hx), one_mul]
  simp_rw [e]
  rw [Fintype.prod_sum]
  refine sum_congr rfl fun r _ => ?_
  rw [prod_mul_distrib]
  congr 1
  by_cases h : av B r
  · rw [ind_t h]; exact (prod_eq_one fun i _ => ind_t (h i)).symm
  · rw [ind_f h]; unfold av at h; push Not at h; obtain ⟨i, hi⟩ := h
    exact (prod_eq_zero (mem_univ i) (ind_f fun H => H hi)).symm
/-- Leaves outside one set per level, weights by level. -/
theorem lv_out' {U : Finset ℕ} (n : ℕ → ℤ) (w : Lf → ℤ) {B : ℕ → Finset Lf} (hB : ∀ j < 4, B j ⊆ Dk 0 j) : ∑ x ∈ (B 0 ∪ B 1 ∪ B 2 ∪ B 3)ᶜ, n (lv 0 x) * w x = ∑ k ∈ range 5, n k * (SW w 0 k - if k < 4 then ∑ x ∈ B k, w x else 0) := by
  have h1 := sum_add_sum_compl (B 0 ∪ B 1 ∪ B 2 ∪ B 3) fun x => n (lv 0 x) * w x
  have dj : ∀ i < 4, ∀ j < 4, i ≠ j → Disjoint (B i) (B j) := fun i hi j hj h => disjoint_left.mpr fun x hx hx' => h ((mem_Dk.mp (hB i hi hx)).symm.trans (mem_Dk.mp (hB j hj hx')))
  rw [sum_union (by rw [disjoint_union_left, disjoint_union_left]; exact ⟨⟨dj 0 (by norm_num) 3 (by norm_num) (by norm_num), dj 1 (by norm_num) 3 (by norm_num) (by norm_num)⟩, dj 2 (by norm_num) 3 (by norm_num) (by norm_num)⟩),
    sum_union (by rw [disjoint_union_left]; exact ⟨dj 0 (by norm_num) 2 (by norm_num) (by norm_num), dj 1 (by norm_num) 2 (by norm_num) (by norm_num)⟩), sum_union (dj 0 (by norm_num) 1 (by norm_num) (by norm_num))] at h1
  have b : ∀ j < 4, ∑ x ∈ B j, n (lv 0 x) * w x = n j * ∑ x ∈ B j, w x := fun j hj => by rw [mul_sum]; exact sum_congr rfl fun x hx => by rw [mem_Dk.mp (hB j hj hx)]
  rw [b 0 (by norm_num), b 1 (by norm_num), b 2 (by norm_num), b 3 (by norm_num), sum_lv] at h1
  have s : ∀ k, ∑ x ∈ Dk 0 k, n (lv 0 x) * w x = n k * SW w 0 k := fun k => by unfold SW; rw [mul_sum]; exact sum_congr rfl fun x hx => by rw [mem_Dk.mp hx]
  simp only [s, sum_range_succ, sum_range_zero] at h1 ⊢
  rw [if_pos (by norm_num), if_pos (by norm_num), if_pos (by norm_num), if_pos (by norm_num), if_neg (by norm_num)]
  linear_combination h1
end
end P512G
/-! # Two owners of one group: the program -/
namespace P512G
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option maxRecDepth 100000
open Finset
local notation "vf" => get (0 : ℕ)
/-- Signed terms `[sign, number, weight]`, equal ones together. -/
def insJ (p n w : ℕ) (L : List (List ℕ)) : List (List ℕ) := List.rec (motive := fun _ => List (List ℕ)) [[p, n, w]]
  (fun r l ih => cond (cond (Nat.beq (get 0 r 0) p) (Nat.beq (get 0 r 2) w) false) ([p, Nat.add (get 0 r 1) n, w] :: l) (r :: ih)) L
def stJ (w : ℕ) (L : List (List ℕ)) : List (List ℕ) := List.rec (motive := fun _ => List (List ℕ)) (insJ 0 1 w L)
  (fun r _ ih => fLL ih fun h => fN (Nat.sub 1 (get 0 r 0)) fun p => fN (Nat.add (get 0 r 2) w) fun s => insJ p (get 0 r 1) s h) L
/-- Nonempty leaf sets of level `j` by sign and weight. -/
def lvJ (W : List ℕ) (j : ℕ) : List (List ℕ) := List.rec (motive := fun _ => List (List ℕ)) [] (fun x _ ih => fLL ih fun h => fN (get 0 W x) fun w => stJ w h) (dkL 0 j)
noncomputable def vlJ (L : List (List ℕ)) (φ : ℕ → ℤ) : ℤ := (L.map fun r => (-1) ^ vf r 0 * ((vf r 1 : ℤ) * φ (vf r 2))).sum
def p2J (L : List (List ℕ)) : Prop := ∀ r ∈ L, vf r 0 < 2
theorem insJ_ok (p n w : ℕ) (L : List (List ℕ)) (φ : ℕ → ℤ) : vlJ (insJ p n w L) φ = (-1) ^ p * (n * φ w) + vlJ L φ := by
  induction L with
  | nil => simp [insJ, vlJ, get_eq]
  | cons r l ih =>
    change vlJ (cond (cond (Nat.beq (get 0 r 0) p) (Nat.beq (get 0 r 2) w) false) ([p, Nat.add (get 0 r 1) n, w] :: l) (r :: insJ p n w l)) φ = _
    rw [cond_beq]
    have q : ∀ t : List ℕ, ∀ m, vlJ (t :: m) φ = (-1) ^ vf t 0 * ((vf t 1 : ℤ) * φ (vf t 2)) + vlJ m φ := fun t m => by unfold vlJ; rw [List.map_cons, List.sum_cons]
    by_cases c : vf r 0 = p ∧ vf r 2 = w
    · rw [if_pos c.1, c.2, show Nat.beq w w = true from Nat.beq_refl w]
      change vlJ ([p, Nat.add (get 0 r 1) n, w] :: l) φ = _
      rw [q, q, c.1, c.2]
      change (-1) ^ p * (((vf r 1 + n : ℕ) : ℤ) * φ w) + _ = _
      push_cast; ring
    · have : (if vf r 0 = p then Nat.beq (vf r 2) w else false) = false := by
        split_ifs with h
        · exact Bool.eq_false_iff.mpr fun h' => c ⟨h, Nat.eq_of_beq_eq_true h'⟩
        · rfl
      rw [this]
      change vlJ (r :: insJ p n w l) φ = _
      rw [q, q, ih]; ring
theorem insJ_2 {p : ℕ} (n w : ℕ) (hp : p < 2) {L : List (List ℕ)} (hL : p2J L) : p2J (insJ p n w L) := by
  induction L with
  | nil => intro r hr; rw [List.mem_singleton.mp hr]; exact hp
  | cons t l ih =>
    change p2J (cond (cond (Nat.beq (get 0 t 0) p) (Nat.beq (get 0 t 2) w) false) ([p, Nat.add (get 0 t 1) n, w] :: l) (t :: insJ p n w l))
    have hl : p2J l := fun r hr => hL r (List.mem_cons_of_mem _ hr)
    cases cond (Nat.beq (get 0 t 0) p) (Nat.beq (get 0 t 2) w) false
    · intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      exacts [hL _ List.mem_cons_self, ih hl r hr]
    · intro r hr
      rcases List.mem_cons.mp hr with rfl | hr
      exacts [hp, hl r hr]
theorem stJ_ok (w : ℕ) {L : List (List ℕ)} (hL : p2J L) : p2J (stJ w L) ∧ ∀ φ, vlJ (stJ w L) φ = φ w + vlJ L φ - vlJ L fun s => φ (s + w) := by
  have gen : ∀ m : List (List ℕ), p2J m → p2J (List.rec (motive := fun _ => List (List ℕ)) (insJ 0 1 w L) (fun r _ ih => fLL ih fun h => fN (Nat.sub 1 (get 0 r 0)) fun p => fN (Nat.add (get 0 r 2) w) fun s => insJ p (get 0 r 1) s h) m : List (List ℕ)) ∧
      ∀ φ, vlJ (List.rec (motive := fun _ => List (List ℕ)) (insJ 0 1 w L) (fun r _ ih => fLL ih fun h => fN (Nat.sub 1 (get 0 r 0)) fun p => fN (Nat.add (get 0 r 2) w) fun s => insJ p (get 0 r 1) s h) m : List (List ℕ)) φ = φ w + vlJ L φ - vlJ m fun s => φ (s + w) := fun m hm => by
    induction m with
    | nil => exact ⟨insJ_2 1 w (by norm_num) hL, fun φ => by change vlJ (insJ 0 1 w L) φ = _; rw [insJ_ok]; simp [vlJ]⟩
    | cons r m ih =>
      obtain ⟨i1, i2⟩ := ih fun r hr => hm r (List.mem_cons_of_mem _ hr)
      have h0 := hm r List.mem_cons_self
      simp only [fLL_eq, fN_eq] at i1 i2 ⊢
      refine ⟨insJ_2 _ _ (by rw [Nat.sub_eq]; omega) i1, fun φ => ?_⟩
      rw [insJ_ok, i2]
      have q : vlJ (r :: m) (fun s => φ (s + w)) = (-1) ^ vf r 0 * ((vf r 1 : ℤ) * φ (vf r 2 + w)) + vlJ m fun s => φ (s + w) := by unfold vlJ; rw [List.map_cons, List.sum_cons]
      have : vf r 0 = 0 ∨ vf r 0 = 1 := by omega
      rw [q]
      rcases this with h | h <;> rw [h] <;> simp only [Nat.sub_eq, Nat.add_eq] <;> norm_num <;> ring
  exact gen L hL
section
attribute [local instance 10] Classical.propDecidable
/-- Nonempty sets of a list of leaves. -/
theorem sets_ok (W : List ℕ) (m : List Lf) (nd : m.Nodup) (φ : ℕ → ℤ) : ∑ B ∈ m.toFinset.powerset, (-1) ^ (B.card + 1) * φ (∑ x ∈ B, wf W x) + φ 0 =
    vlJ (List.rec (motive := fun _ => List (List ℕ)) [] (fun x _ ih => fLL ih fun h => fN (get 0 W x) fun w => stJ w h) (m.map Fin.val) : List (List ℕ)) φ ∧
    p2J (List.rec (motive := fun _ => List (List ℕ)) [] (fun x _ ih => fLL ih fun h => fN (get 0 W x) fun w => stJ w h) (m.map Fin.val) : List (List ℕ)) := by
  induction m generalizing φ with
  | nil => exact ⟨by simp [vlJ], fun r hr => by simp at hr⟩
  | cons x m ih =>
    obtain ⟨h1, h2⟩ := List.nodup_cons.mp nd
    have hx : x ∉ m.toFinset := fun h => h1 (List.mem_toFinset.mp h)
    simp only [List.map_cons, fLL_eq, fN_eq] at ih ⊢
    obtain ⟨s1, s2⟩ := stJ_ok (vf W x.val) (ih h2 φ).2
    refine ⟨?_, s1⟩
    rw [s2, ← (ih h2 φ).1, ← (ih h2 fun s => φ (s + vf W x.val)).1, List.toFinset_cons, sum_powerset_insert hx]
    have e : ∀ B ∈ m.toFinset.powerset, (-1 : ℤ) ^ ((insert x B).card + 1) * φ (∑ y ∈ insert x B, wf W y) = -((-1) ^ (B.card + 1) * φ (∑ y ∈ B, wf W y + vf W x.val)) := fun B hB => by
      have : x ∉ B := fun h => hx (mem_powerset.mp hB h)
      rw [card_insert_of_notMem this, sum_insert this, add_comm (wf W x), pow_succ _ (B.card + 1)]
      change _ * φ (_ + vf W x.val) = _
      ring
    rw [sum_congr rfl e, sum_neg_distrib, Nat.zero_add]; ring
theorem dk_list : ∀ j < 4, ∃ m : List Lf, m.Nodup ∧ m.toFinset = Dk 0 j ∧ m.map Fin.val = dkL 0 j := by
  intro j hj
  refine ⟨(List.finRange 16).filter fun x => lv 0 x = j, (List.nodup_finRange 16).filter _, ?_, ?_⟩ <;> revert j <;> decide +kernel
/-- Terms of one level. -/
def LXJ (W As : List ℕ) (j : ℕ) : List (List ℕ) := cond (memb As j) (lvJ W j) [[0, 1, 0]]
theorem LXJ_ok (W As : List ℕ) {j : ℕ} (hj : j < 4) (φ : ℕ → ℤ) : ∑ B ∈ PB As.toFinset j, sgB As.toFinset j B * φ (∑ x ∈ B, wf W x) = vlJ (LXJ W As j) φ := by
  unfold PB sgB LXJ
  by_cases c : j ∈ As
  · rw [if_pos (List.mem_toFinset.mpr c), (memb_iff As j).mpr c]
    simp only [if_pos (List.mem_toFinset.mpr c)]
    obtain ⟨m, nd, m1, m2⟩ := dk_list j hj
    have := (sets_ok W m nd φ).1
    rw [m1, m2, ← add_sum_erase _ _ (empty_mem_powerset _), card_empty, sum_empty] at this
    change _ = vlJ (lvJ W j) φ
    unfold lvJ
    rw [← this]; ring
  · rw [if_neg fun h => c (List.mem_toFinset.mp h), Bool.eq_false_iff.mpr fun h => c ((memb_iff As j).mp h)]
    simp only [if_neg fun h => c (List.mem_toFinset.mp h)]
    change _ = vlJ [[0, 1, 0]] φ
    simp [vlJ, get_eq]
end
end P512G
/-! # Two owners of one group: program and sum -/
namespace P512G
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option maxRecDepth 100000
open Finset
local notation "vf" => get (0 : ℕ)
section
attribute [local instance 10] Classical.propDecidable
variable {V : Type} [Fintype V] {dg : V → ℕ → ℕ} {Z : Type} [Fintype Z] [DecidableEq Z]
/-- Weight left at level `k`. -/
def xS (S s : List ℕ) (k : ℕ) : ℤ := ((vf S k - vf s k : ℕ) : ℤ)
noncomputable def gS (dg : V → ℕ → ℕ) (c : ℕ → ℕ) (S s : List ℕ) (a : ℕ) (K : Finset ℕ) : ℤ := ∑ w, (∑ k ∈ range 5, nv dg c (thr c K (dg w)) k * xS S s k) ^ a
noncomputable def psJ (dg : V → ℕ → ℕ) (c : ℕ → ℕ) (S : List ℕ) (a a' b : ℕ) (K L : Finset ℕ) (s : List ℕ) : ℤ := gS dg c S s a K * gS dg c S s a' L * (∑ k ∈ range 5, xS S s k) ^ b
theorem grp3 {M M' : Finset Z} (dj : Disjoint M M') (α β γ : ℤ) : ∏ i : Z, (if i ∈ M then α else if i ∈ M' then β else γ) = α ^ M.card * β ^ M'.card * γ ^ (Fintype.card Z - M.card - M'.card) := by
  rw [prod_ite, prod_const, prod_ite, prod_const, prod_const, filter_filter, filter_filter, ← mul_assoc]
  have e1 : univ.filter (fun i => i ∈ M) = M := by ext; simp
  have e2 : univ.filter (fun i => i ∉ M ∧ i ∈ M') = M' := by ext i; simp only [mem_filter, mem_univ, true_and]; exact ⟨fun h => h.2, fun h => ⟨disjoint_right.mp dj h, h⟩⟩
  have e3 : univ.filter (fun i => i ∉ M ∧ i ∉ M') = (M ∪ M')ᶜ := by ext i; simp
  rw [e1, e2, e3, card_compl, card_union_of_disjoint dj, Nat.sub_sub]
theorem mem_pr (M : Finset Z) (g : Z → ℤ) : ∏ i : M, g i = ∏ i, if i ∈ M then g i else 1 := by
  rw [prod_coe_sort M g, prod_ite_mem, univ_inter]
theorem swS (W : List ℕ) {j : ℕ} (hj : j < 5) : vf (swL W 0) j = ∑ x ∈ Dk 0 j, wf W x := by unfold swL; rw [get_tab 0 _ hj]; exact sumW_eq W 0 hj
/-- Fixed words and avoided sets. -/
theorem one3 {M M' : Finset Z} (dj : Disjoint M M') (W : List ℕ) (n n' : ℕ → ℤ) {B : ℕ → Finset Lf} (hB : ∀ j < 4, B j ⊆ Dk 0 j) :
    ∑ r : Z → Lf, ind (av (B 0 ∪ B 1 ∪ B 2 ∪ B 3) r) * ((∏ i : M, n (lv 0 (r i))) * (∏ i : M', n' (lv 0 (r i))) * ∏ i, (wf W (r i) : ℤ)) =
      (∑ k ∈ range 5, n k * xS (swL W 0) [∑ x ∈ B 0, wf W x, ∑ x ∈ B 1, wf W x, ∑ x ∈ B 2, wf W x, ∑ x ∈ B 3, wf W x] k) ^ M.card *
      (∑ k ∈ range 5, n' k * xS (swL W 0) [∑ x ∈ B 0, wf W x, ∑ x ∈ B 1, wf W x, ∑ x ∈ B 2, wf W x, ∑ x ∈ B 3, wf W x] k) ^ M'.card *
      (∑ k ∈ range 5, xS (swL W 0) [∑ x ∈ B 0, wf W x, ∑ x ∈ B 1, wf W x, ∑ x ∈ B 2, wf W x, ∑ x ∈ B 3, wf W x] k) ^ (Fintype.card Z - M.card - M'.card) := by
  have e : ∀ r : Z → Lf, (∏ i : M, n (lv 0 (r i))) * (∏ i : M', n' (lv 0 (r i))) * ∏ i, (wf W (r i) : ℤ) = ∏ i, (fun i x => (if i ∈ M then n (lv 0 x) else if i ∈ M' then n' (lv 0 x) else 1) * (wf W x : ℤ)) i (r i) := fun r => by
    rw [mem_pr M fun i => n (lv 0 (r i)), mem_pr M' fun i => n' (lv 0 (r i)), ← prod_mul_distrib, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    by_cases h : i ∈ M
    · simp [h, disjoint_left.mp dj h]
    · simp [h]
  have x : ∀ n : ℕ → ℤ, ∑ x ∈ (B 0 ∪ B 1 ∪ B 2 ∪ B 3)ᶜ, n (lv 0 x) * (wf W x : ℤ) = ∑ k ∈ range 5, n k * xS (swL W 0) [∑ x ∈ B 0, wf W x, ∑ x ∈ B 1, wf W x, ∑ x ∈ B 2, wf W x, ∑ x ∈ B 3, wf W x] k := fun n => by
    rw [lv_out' (U := ∅) n (fun x => (wf W x : ℤ)) hB]
    refine sum_congr rfl fun k hk => ?_
    have hk := mem_range.mp hk
    unfold xS SW
    congr 1
    have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
    have le : ∀ j < 4, ∑ x ∈ B j, wf W x ≤ ∑ x ∈ Dk 0 j, wf W x := fun j hj => sum_le_sum_of_subset (hB j hj)
    rcases this with rfl | rfl | rfl | rfl | rfl
    · rw [if_pos (by norm_num), swS W (by norm_num)]; change _ = ((_ - ∑ x ∈ B 0, wf W x : ℕ) : ℤ); rw [Nat.cast_sub (le 0 (by norm_num))]; push_cast; rfl
    · rw [if_pos (by norm_num), swS W (by norm_num)]; change _ = ((_ - ∑ x ∈ B 1, wf W x : ℕ) : ℤ); rw [Nat.cast_sub (le 1 (by norm_num))]; push_cast; rfl
    · rw [if_pos (by norm_num), swS W (by norm_num)]; change _ = ((_ - ∑ x ∈ B 2, wf W x : ℕ) : ℤ); rw [Nat.cast_sub (le 2 (by norm_num))]; push_cast; rfl
    · rw [if_pos (by norm_num), swS W (by norm_num)]; change _ = ((_ - ∑ x ∈ B 3, wf W x : ℕ) : ℤ); rw [Nat.cast_sub (le 3 (by norm_num))]; push_cast; rfl
    · rw [if_neg (by norm_num), swS W (by norm_num)]; change _ = ((_ - 0 : ℕ) : ℤ); rw [Nat.sub_zero, sub_zero]; push_cast; rfl
  refine ((sum_congr rfl fun r _ => by rw [e r]).trans (av_sum (B 0 ∪ B 1 ∪ B 2 ∪ B 3) fun i x => (if i ∈ M then n (lv 0 x) else if i ∈ M' then n' (lv 0 x) else 1) * (wf W x : ℤ))).trans ?_
  rw [← x n, ← x n']
  have x1 := x fun _ => 1
  simp only [one_mul] at x1
  rw [← x1, ← grp3 dj]
  refine prod_congr rfl fun i _ => ?_
  split_ifs
  · rfl
  · rfl
  · exact sum_congr rfl fun x _ => one_mul _
theorem PB_sub {U : Finset ℕ} {j : ℕ} {B : Finset Lf} (h : B ∈ PB U j) : B ⊆ Dk 0 j := by
  unfold PB at h
  split_ifs at h
  · exact mem_powerset.mp (mem_of_mem_erase h)
  · rw [mem_singleton.mp h]; exact empty_subset _
/-- **Two owners.** -/
theorem jt_sem {c : ℕ → ℕ} (hdg : ∀ v, ∀ k < 4, dg v k ≤ c k) {M M' : Finset Z} (dj : Disjoint M M') (W : List ℕ) :
    ∑ r : Z → Lf, c1 dg M 0 r * c1 dg M' 0 r * ∏ i, (wf W (r i) : ℤ) = ∑ K ∈ (range 4).powerset, ∑ L ∈ (range 4).powerset, (-1) ^ (K.card + L.card) *
      ∑ B0 ∈ PB (K ∪ L) 0, ∑ B1 ∈ PB (K ∪ L) 1, ∑ B2 ∈ PB (K ∪ L) 2, ∑ B3 ∈ PB (K ∪ L) 3, sgB (K ∪ L) 0 B0 * sgB (K ∪ L) 1 B1 * sgB (K ∪ L) 2 B2 * sgB (K ∪ L) 3 B3 *
        psJ dg c (swL W 0) M.card M'.card (Fintype.card Z - M.card - M'.card) K L [∑ x ∈ B0, wf W x, ∑ x ∈ B1, wf W x, ∑ x ∈ B2, wf W x, ∑ x ∈ B3, wf W x] := by
  have e : ∀ r : Z → Lf, c1 dg M 0 r * c1 dg M' 0 r * ∏ i, (wf W (r i) : ℤ) = ∑ K ∈ (range 4).powerset, ∑ L ∈ (range 4).powerset, (-1) ^ (K.card + L.card) *
      (ind (nfl (K ∪ L) r) * (bt dg c M K r * bt dg c M' L r * ∏ i, (wf W (r i) : ℤ))) := fun r => by
    rw [c1_eq hdg M r, c1_eq hdg M' r, sum_mul_sum, sum_mul]
    refine sum_congr rfl fun K _ => ?_
    rw [sum_mul]
    refine sum_congr rfl fun L _ => ?_
    rw [← nfl_un, pow_add]; ring
  simp_rw [e]
  rw [sum_comm]
  refine sum_congr rfl fun K hK => ?_
  rw [sum_comm]
  refine sum_congr rfl fun L hL => ?_
  rw [← mul_sum]
  congr 1
  have hU : K ∪ L ⊆ range 4 := union_subset (mem_powerset.mp hK) (mem_powerset.mp hL)
  simp_rw [nfl_sum hU, sum_mul]
  rw [sum_comm]; refine sum_congr rfl fun B0 h0 => ?_
  rw [sum_comm]; refine sum_congr rfl fun B1 h1 => ?_
  rw [sum_comm]; refine sum_congr rfl fun B2 h2 => ?_
  rw [sum_comm]; refine sum_congr rfl fun B3 h3 => ?_
  simp_rw [mul_assoc (sgB (K ∪ L) 0 B0 * sgB (K ∪ L) 1 B1 * sgB (K ∪ L) 2 B2 * sgB (K ∪ L) 3 B3)]
  rw [← mul_sum]
  congr 1
  have o := fun w y => one3 dj W (fun k => nv dg c (thr c K (dg w)) k) (fun k => nv dg c (thr c L (dg y)) k) (B := fun j => if j = 0 then B0 else if j = 1 then B1 else if j = 2 then B2 else B3) fun j hj => by
    have : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl
    exacts [PB_sub h0, PB_sub h1, PB_sub h2, PB_sub h3]
  simp only [if_true, one_ne_zero, if_false, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, show (3 : ℕ) ≠ 2 by norm_num] at o
  unfold psJ gS
  rw [sum_mul_sum, sum_mul]
  simp_rw [sum_mul, ← o]
  simp_rw [sum_comm (s := (univ : Finset V)) (t := (univ : Finset (Z → Lf)))]
  refine sum_congr rfl fun r _ => ?_
  simp_rw [← mul_sum, ← sum_mul]
  unfold bt
  rw [sum_mul_sum]
end
end P512G
/-! # Two owners of one group: the checked table -/
namespace P512G
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option maxRecDepth 100000
open Finset
local notation "vf" => get (0 : ℕ)
/-- Avoided sets of all levels: `[sign, number, weight by level]`. -/
def CBJ (W As : List ℕ) : List (List ℕ) := fLL (LXJ W As 0) fun l0 => fLL (LXJ W As 1) fun l1 => fLL (LXJ W As 2) fun l2 => fLL (LXJ W As 3) fun l3 =>
  fm (fun r0 => fm (fun r1 => fm (fun r2 => mp (fun r3 => [Nat.add (Nat.add (Nat.add (get 0 r0 0) (get 0 r1 0)) (get 0 r2 0)) (get 0 r3 0),
    Nat.mul (Nat.mul (Nat.mul (get 0 r0 1) (get 0 r1 1)) (get 0 r2 1)) (get 0 r3 1), get 0 r0 2, get 0 r1 2, get 0 r2 2, get 0 r3 2]) l3) l2) l1) l0
/-- `acc + [p, p φ, p φ², ...]`. -/
def adP (φ : ℕ) (acc : List ℕ) : ℕ → List ℕ := List.rec (motive := fun _ => ℕ → List ℕ) (fun _ => []) (fun x _ ih p => Nat.add x p :: fN (Nat.mul p φ) ih) acc
def dtF (s : List ℕ) : List ℕ → ℕ := List.rec (motive := fun _ => List ℕ → ℕ) (fun _ => 0) (fun x _ ih l => Nat.add (Nat.mul (get 0 l 0) x) (ih (List.tail l))) s
/-- `owG` with running powers. -/
def owF (A : ℕ) (s : List ℕ) (g : List (List ℕ)) : List ℕ := List.rec (motive := fun _ => List ℕ → List ℕ) (fun acc => acc) (fun c _ ih acc => fN (dtF s (List.tail c)) fun φ => fN (get 0 c 0) fun n => fL (adP φ acc n) ih) g (tab A fun _ => 0)
theorem adP_ok (φ : ℕ) (acc : List ℕ) (p : ℕ) : (adP φ acc p).length = acc.length ∧ ∀ a < acc.length, vf (adP φ acc p) a = vf acc a + p * φ ^ a := by
  induction acc generalizing p with
  | nil => exact ⟨rfl, fun a ha => by simp at ha⟩
  | cons x l ih =>
    have e : adP φ (x :: l) p = (x + p) :: adP φ l (p * φ) := by change Nat.add x p :: fN (Nat.mul p φ) (adP φ l) = _; rw [fN_eq]; rfl
    rw [e]
    refine ⟨by rw [List.length_cons, List.length_cons, (ih _).1], fun a ha => ?_⟩
    cases a with
    | zero => change x + p = x + p * φ ^ 0; rw [pow_zero, mul_one]
    | succ a => change vf (adP φ l (p * φ)) a = vf l a + _; rw [(ih _).2 a (by simpa using ha), pow_succ']; ring
theorem dtF_eq (s l : List ℕ) : dtF s l = ∑ k ∈ range s.length, vf l k * vf s k := by
  induction s generalizing l with
  | nil => rfl
  | cons x s ih =>
    change vf l 0 * x + dtF s l.tail = _
    rw [ih, List.length_cons, sum_range_succ', add_comm]
    congr 1
    exact sum_congr rfl fun k _ => by rw [tail_get]; rfl
theorem owF_eq {A : ℕ} {s : List ℕ} (hs : s.length = 5) (g : List (List ℕ)) {a : ℕ} (ha : a < A) : vf (owF A s g) a = vf (owG A s g) a := by
  have gen : ∀ (g : List (List ℕ)) (acc : List ℕ), acc.length = A → vf ((List.rec (motive := fun _ => List ℕ → List ℕ) (fun acc => acc) (fun c _ ih acc => fN (dtF s (List.tail c)) fun φ => fN (get 0 c 0) fun n => fL (adP φ acc n) ih) g : List ℕ → List ℕ) acc) a =
      vf acc a + (g.map fun r => vf r 0 * dot s r ^ a).sum := fun g => by
    induction g with
    | nil => intro acc _; simp
    | cons c g ih =>
      intro acc h
      simp only [fN_eq, fL_eq] at ih ⊢
      obtain ⟨a1, a2⟩ := adP_ok (dtF s c.tail) acc (vf c 0)
      rw [ih _ (a1.trans h), a2 a (by omega), List.map_cons, List.sum_cons, add_assoc]
      congr 3
      unfold dot
      rw [dtF_eq, hs, an_eq, zero_add, sumR]
      exact congrArg (· ^ a) (sum_congr rfl fun k _ => by rw [tail_get]; rfl)
  unfold owF owG
  rw [gen g _ (by simp [tab, mp_eq]), get_tab 0 _ ha, xG_eq _ _ _ _ a ha, z12_eq]
/-- Own signatures that avoid the sets of `r`, levels `i` open (their own weight does not count). -/
def gJ (A : ℕ) (G : List (List (List ℕ))) (S : List ℕ) (U : ℕ) (r : List ℕ) (i : ℕ) : List ℕ := cond (Nat.beq (Nat.lor i U) U)
  (fL (tab 5 fun k => cond (memb (sI i) k) 0 (Nat.sub (get 0 S k) (get 0 (List.tail (List.tail r)) k))) fun s => owF A s (get [] G i)) []
/-- `[sign, number, weight left, U]`, own parts. -/
def tJ (A : ℕ) (G : List (List (List ℕ))) (S : List ℕ) (U : ℕ) (r : List ℕ) : List (List ℕ) := fL r fun r =>
  [get 0 r 0, get 0 r 1, an (fun k => Nat.sub (get 0 S k) (get 0 (List.tail (List.tail r)) k)) (List.range 5) 0, U] :: tab 16 (gJ A G S U r)
def KJ (A : ℕ) (G : List (List (List ℕ))) (W : List ℕ) : List (List (List ℕ)) := fL (swL W 0) fun S => fm (fun U => mp (tJ A G S U) (fL (sI U) fun As => CBJ W As)) (List.range 16)
/-- Terms of one sign for `a`, `a'` own signatures: number, weight left. -/
def lJ (PR K : List (List (List ℕ))) (a a' s : ℕ) : List (List ℕ) := mp (fun t => fL (get [] t 0) fun h =>
  [Nat.mul (get 0 h 1) (an (fun ij => Nat.mul (get 0 (get [] t (Nat.succ (get 0 ij 0))) a) (get 0 (get [] t (Nat.succ (get 0 ij 1))) a')) (get [] PR (Nat.add (Nat.mul 16 (Nat.mod (Nat.add s (get 0 h 0)) 2)) (get 0 h 3))) 0), get 0 h 2]) K
def vJ (l : List (List ℕ)) (b : ℕ) : ℕ := an (fun t => Nat.mul (get 0 t 0) (Nat.pow (get 0 t 1) b)) l 0

section
attribute [local instance 10] Classical.propDecidable
theorem CBJ_ok (W As : List ℕ) (Ψ : List ℕ → ℤ) : ((CBJ W As).map fun r => (-1 : ℤ) ^ vf r 0 * ((vf r 1 : ℤ) * Ψ r.tail.tail)).sum =
    ∑ B0 ∈ PB As.toFinset 0, ∑ B1 ∈ PB As.toFinset 1, ∑ B2 ∈ PB As.toFinset 2, ∑ B3 ∈ PB As.toFinset 3, sgB As.toFinset 0 B0 * sgB As.toFinset 1 B1 * sgB As.toFinset 2 B2 * sgB As.toFinset 3 B3 *
      Ψ [∑ x ∈ B0, wf W x, ∑ x ∈ B1, wf W x, ∑ x ∈ B2, wf W x, ∑ x ∈ B3, wf W x] := by
  have e : ∀ B0 B1 B2, ∑ B3 ∈ PB As.toFinset 3, sgB As.toFinset 0 B0 * sgB As.toFinset 1 B1 * sgB As.toFinset 2 B2 * sgB As.toFinset 3 B3 * Ψ [∑ x ∈ B0, wf W x, ∑ x ∈ B1, wf W x, ∑ x ∈ B2, wf W x, ∑ x ∈ B3, wf W x] =
      sgB As.toFinset 0 B0 * (sgB As.toFinset 1 B1 * (sgB As.toFinset 2 B2 * vlJ (LXJ W As 3) fun s3 => Ψ [∑ x ∈ B0, wf W x, ∑ x ∈ B1, wf W x, ∑ x ∈ B2, wf W x, s3])) := fun B0 B1 B2 => by
    rw [← LXJ_ok W As (by norm_num : 3 < 4), mul_sum, mul_sum, mul_sum]; exact sum_congr rfl fun B3 _ => by ring
  simp_rw [e, ← mul_sum]
  have e2 : ∀ B0 B1, ∑ B2 ∈ PB As.toFinset 2, sgB As.toFinset 2 B2 * (vlJ (LXJ W As 3) fun s3 => Ψ [∑ x ∈ B0, wf W x, ∑ x ∈ B1, wf W x, ∑ x ∈ B2, wf W x, s3]) = _ := fun B0 B1 =>
    LXJ_ok W As (by norm_num : 2 < 4) fun s2 => vlJ (LXJ W As 3) fun s3 => Ψ [∑ x ∈ B0, wf W x, ∑ x ∈ B1, wf W x, s2, s3]
  simp_rw [e2]
  have e1 : ∀ B0, ∑ B1 ∈ PB As.toFinset 1, sgB As.toFinset 1 B1 * (vlJ (LXJ W As 2) fun s2 => vlJ (LXJ W As 3) fun s3 => Ψ [∑ x ∈ B0, wf W x, ∑ x ∈ B1, wf W x, s2, s3]) = _ := fun B0 =>
    LXJ_ok W As (by norm_num : 1 < 4) fun s1 => vlJ (LXJ W As 2) fun s2 => vlJ (LXJ W As 3) fun s3 => Ψ [∑ x ∈ B0, wf W x, s1, s2, s3]
  simp_rw [e1]
  rw [LXJ_ok W As (by norm_num : 0 < 4) fun s0 => vlJ (LXJ W As 1) fun s1 => vlJ (LXJ W As 2) fun s2 => vlJ (LXJ W As 3) fun s3 => Ψ [s0, s1, s2, s3]]
  unfold CBJ vlJ
  simp only [fLL_eq]
  rw [fm_eq, flat_sum]
  refine congrArg List.sum (List.map_congr_left fun r0 _ => ?_)
  rw [fm_eq, flat_sum, ← List.sum_map_mul_left, ← List.sum_map_mul_left]
  refine congrArg List.sum (List.map_congr_left fun r1 _ => ?_)
  rw [fm_eq, flat_sum, ← List.sum_map_mul_left, ← List.sum_map_mul_left, ← List.sum_map_mul_left, ← List.sum_map_mul_left]
  refine congrArg List.sum (List.map_congr_left fun r2 _ => ?_)
  rw [mp_eq, List.map_map]
  simp only [← List.sum_map_mul_left]
  refine congrArg List.sum (List.map_congr_left fun r3 _ => ?_)
  simp only [Function.comp]
  change (-1 : ℤ) ^ (vf r0 0 + vf r1 0 + vf r2 0 + vf r3 0) * (((vf r0 1 * vf r1 1 * vf r2 1 * vf r3 1 : ℕ) : ℤ) * Ψ [vf r0 2, vf r1 2, vf r2 2, vf r3 2]) = _
  rw [pow_add, pow_add, pow_add]; push_cast; ring
variable {V : Type} [Fintype V] {dg : V → ℕ → ℕ} {cp : List ℕ} {NT : T4} (h : CdOk dg cp NT)
theorem sum_map_comm' {α : Type} (l : List α) (R : Finset ℕ) (f : α → ℕ → ℤ) : (l.map fun a => ∑ i ∈ R, f a i).sum = ∑ i ∈ R, (l.map fun a => f a i).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, sum_add_distrib, ih]
theorem rg2 (f : ℕ → ℤ) : ∑ s ∈ range 2, (-1) ^ s * f s = f 0 - f 1 := by rw [sum_range_succ, sum_range_one]; ring
theorem lor_ok : ∀ i < 16, ∀ j < 16, Nat.lor i (uix i j % 16) = uix i j % 16 ∧ Nat.lor j (uix i j % 16) = uix i j % 16 := by decide +kernel
include h
theorem gJ_eq {A a : ℕ} (ha : a < A) (S r : List ℕ) {U i : ℕ} (hi : i < 16) (hU : Nat.lor i U = U) : (vf (gJ A (grT NT cp 1) S U r i) a : ℤ) = gS dg (vf cp) S r.tail.tail a (sI i).toFinset := by
  obtain ⟨nd, l4⟩ := sI_ok i hi
  have eG : get [] (grT NT cp 1) i = grG NT cp 1 (sI i) := by unfold grT; exact get_mp [] [] _ _ (lt_of_lt_of_eq hi (by decide))
  unfold gJ
  rw [hU, show Nat.beq U U = true from Nat.beq_refl U, cond_true, fL_eq, eG, owF_eq (by simp [tab, mp_eq]) _ ha, owG_eq h (tg1 h) l4 nd _ a ha]
  unfold gS CC
  refine sum_congr rfl fun w _ => ?_
  congr 1
  refine sum_congr rfl fun k hk => ?_
  beta_reduce
  rw [get_tab 0 _ (mem_range.mp hk)]
  by_cases c : k ∈ sI i
  · rw [nv_op (h.le w) (List.mem_toFinset.mpr c) (l4 k c), zero_mul, zero_mul]
  · rw [Bool.eq_false_iff.mpr fun h => c ((memb_iff _ _).mp h)]; rfl
/-- **Two owners: the program.** -/
theorem vJ_ok {A : ℕ} {Z : Type} [Fintype Z] [DecidableEq Z] {M M' : Finset Z} (dj : Disjoint M M') (ha : M.card < A) (ha' : M'.card < A) (W : List ℕ) :
    (vJ (lJ PRg (KJ A (grT NT cp 1) W) M.card M'.card 0) (Fintype.card Z - M.card - M'.card) : ℤ) - vJ (lJ PRg (KJ A (grT NT cp 1) W) M.card M'.card 1) (Fintype.card Z - M.card - M'.card) =
      ∑ r : Z → Lf, c1 dg M 0 r * c1 dg M' 0 r * ∏ i, (wf W (r i) : ℤ) := by
  generalize hb : Fintype.card Z - M.card - M'.card = b
  have hp : ∀ s, (vJ (lJ PRg (KJ A (grT NT cp 1) W) M.card M'.card s) b : ℤ) = ∑ U ∈ range 16, ((CBJ W (sI U)).map fun r => (vf r 1 : ℤ) *
      ((((get [] PRg (16 * ((s + vf r 0) % 2) + U)).map fun ij => (vf (gJ A (grT NT cp 1) (swL W 0) U r (vf ij 0)) M.card : ℤ) * vf (gJ A (grT NT cp 1) (swL W 0) U r (vf ij 1)) M'.card).sum) * (∑ k ∈ range 5, xS (swL W 0) r.tail.tail k) ^ b)).sum := fun s => by
    unfold vJ lJ KJ
    rw [an_eq, zero_add, fL_eq, mp_eq, List.map_map, fm_eq, Nat.cast_list_sum, List.map_map, flat_sum, sumR]
    refine sum_congr rfl fun U hU => ?_
    rw [fL_eq, mp_eq, List.map_map]
    refine congrArg List.sum (List.map_congr_left fun r _ => ?_)
    simp only [Function.comp, tJ, fL_eq]
    generalize hL : get [] PRg (16 * ((s + vf r 0) % 2) + U) = L
    have bd : ∀ ij ∈ L, vf ij 0 < 16 ∧ vf ij 1 < 16 := by
      have q : ∀ u < 32, ∀ ij ∈ get [] PRg u, vf ij 0 < 16 ∧ vf ij 1 < 16 := by decide +kernel
      rw [← hL]; exact q _ (by have := mem_range.mp hU; omega)
    have p1 : ∀ H : List ℕ, ∀ ij ∈ L, Nat.mul (vf (get [] (H :: tab 16 (gJ A (grT NT cp 1) (swL W 0) U r)) (Nat.succ (vf ij 0))) M.card)
        (vf (get [] (H :: tab 16 (gJ A (grT NT cp 1) (swL W 0) U r)) (Nat.succ (vf ij 1))) M'.card) =
        vf (gJ A (grT NT cp 1) (swL W 0) U r (vf ij 0)) M.card * vf (gJ A (grT NT cp 1) (swL W 0) U r (vf ij 1)) M'.card   := fun H ij hij => by
      change vf (get [] (tab 16 (gJ A (grT NT cp 1) (swL W 0) U r)) (vf ij 0)) M.card * vf (get [] (tab 16 (gJ A (grT NT cp 1) (swL W 0) U r)) (vf ij 1)) M'.card = _
      rw [get_tab [] _ (bd ij hij).1, get_tab [] _ (bd ij hij).2]
    change ((vf r 1 * an _ (get [] PRg (16 * ((s + vf r 0) % 2) + U)) 0 * (an (fun k => Nat.sub (get 0 (swL W 0) k) (get 0 (List.tail (List.tail r)) k)) (List.range 5) 0) ^ b : ℕ) : ℤ) = _
    rw [hL, an_eq, an_eq, zero_add, zero_add, List.map_congr_left (p1 _), sumR]
    unfold xS
    push_cast [Nat.cast_list_sum, List.map_map]
    rw [mul_assoc]; rfl
  have q1 : ∀ U ∈ range 16, ∀ r ∈ CBJ W (sI U), ∀ s < 2, ((get [] PRg (16 * s + U)).map fun ij => (vf (gJ A (grT NT cp 1) (swL W 0) U r (vf ij 0)) M.card : ℤ) * vf (gJ A (grT NT cp 1) (swL W 0) U r (vf ij 1)) M'.card).sum =
      ∑ i ∈ range 16, ∑ j ∈ range 16, if uix i j = 16 * s + U then gS dg (vf cp) (swL W 0) r.tail.tail M.card (sI i).toFinset * gS dg (vf cp) (swL W 0) r.tail.tail M'.card (sI j).toFinset else 0 := fun U hU r _ s hs => by
    have hU := mem_range.mp hU
    rw [PR_sum (fun i j => (vf (gJ A (grT NT cp 1) (swL W 0) U r i) M.card : ℤ) * vf (gJ A (grT NT cp 1) (swL W 0) U r j) M'.card) (by omega)]
    refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
    split_ifs with c
    · obtain ⟨l1, l2⟩ := lor_ok i (mem_range.mp hi) j (mem_range.mp hj)
      rw [c, show (16 * s + U) % 16 = U by omega] at l1 l2
      rw [gJ_eq h ha _ r (mem_range.mp hi) l1, gJ_eq h ha' _ r (mem_range.mp hj) l2]
    · rfl
  have q2 : ∀ U ∈ range 16, ∀ r ∈ CBJ W (sI U), (vf r 1 : ℤ) * (((get [] PRg (16 * ((0 + vf r 0) % 2) + U)).map fun ij => (vf (gJ A (grT NT cp 1) (swL W 0) U r (vf ij 0)) M.card : ℤ) * vf (gJ A (grT NT cp 1) (swL W 0) U r (vf ij 1)) M'.card).sum * (∑ k ∈ range 5, xS (swL W 0) r.tail.tail k) ^ b) -
      (vf r 1 : ℤ) * (((get [] PRg (16 * ((1 + vf r 0) % 2) + U)).map fun ij => (vf (gJ A (grT NT cp 1) (swL W 0) U r (vf ij 0)) M.card : ℤ) * vf (gJ A (grT NT cp 1) (swL W 0) U r (vf ij 1)) M'.card).sum * (∑ k ∈ range 5, xS (swL W 0) r.tail.tail k) ^ b) =
      ∑ s ∈ range 2, (-1) ^ s * ∑ i ∈ range 16, ∑ j ∈ range 16, if uix i j = 16 * s + U then (-1 : ℤ) ^ vf r 0 * ((vf r 1 : ℤ) * psJ dg (vf cp) (swL W 0) M.card M'.card b (sI i).toFinset (sI j).toFinset r.tail.tail) else 0 := fun U hU r hr => by
    have f : ∀ s, (∑ i ∈ range 16, ∑ j ∈ range 16, if uix i j = 16 * s + U then (-1 : ℤ) ^ vf r 0 * ((vf r 1 : ℤ) * psJ dg (vf cp) (swL W 0) M.card M'.card b (sI i).toFinset (sI j).toFinset r.tail.tail) else 0) =
        (-1 : ℤ) ^ vf r 0 * ((vf r 1 : ℤ) * ((∑ i ∈ range 16, ∑ j ∈ range 16, if uix i j = 16 * s + U then gS dg (vf cp) (swL W 0) r.tail.tail M.card (sI i).toFinset * gS dg (vf cp) (swL W 0) r.tail.tail M'.card (sI j).toFinset else 0) * (∑ k ∈ range 5, xS (swL W 0) r.tail.tail k) ^ b)) := fun s => by
      simp only [sum_mul, mul_sum]
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      split_ifs
      · rfl
      · simp
    rw [rg2, f, f, ← q1 U hU r hr 0 (by norm_num), ← q1 U hU r hr 1 (by norm_num)]
    rcases Nat.mod_two_eq_zero_or_one (vf r 0) with c | c
    · rw [show (0 + vf r 0) % 2 = 0 by omega, show (1 + vf r 0) % 2 = 1 by omega, neg_one_pow_eq_pow_mod_two (n := vf r 0), c]; ring
    · rw [show (0 + vf r 0) % 2 = 1 by omega, show (1 + vf r 0) % 2 = 0 by omega, neg_one_pow_eq_pow_mod_two (n := vf r 0), c]; ring
  have q3 : (vJ (lJ PRg (KJ A (grT NT cp 1) W) M.card M'.card 0) b : ℤ) - vJ (lJ PRg (KJ A (grT NT cp 1) W) M.card M'.card 1) b = ∑ U ∈ range 16, ∑ s ∈ range 2, (-1 : ℤ) ^ s * ∑ i ∈ range 16, ∑ j ∈ range 16, if uix i j = 16 * s + U then
      ((CBJ W (sI U)).map fun r => (-1 : ℤ) ^ vf r 0 * ((vf r 1 : ℤ) * psJ dg (vf cp) (swL W 0) M.card M'.card b (sI i).toFinset (sI j).toFinset r.tail.tail)).sum else 0 := by
    rw [hp, hp, ← sum_sub_distrib]
    refine sum_congr rfl fun U hU => ?_
    rw [map_sub_sum, List.map_congr_left (q2 U hU), sum_map_comm']
    refine sum_congr rfl fun s _ => ?_
    rw [List.sum_map_mul_left, sum_map_comm']
    congr 1
    refine sum_congr rfl fun i _ => ?_
    rw [sum_map_comm']
    refine sum_congr rfl fun j _ => ?_
    split_ifs
    · rfl
    · simp
  rw [q3]
  have r1 := rix fun u => (-1 : ℤ) ^ (u / 16) * ∑ i ∈ range 16, ∑ j ∈ range 16, if uix i j = u then
      ((CBJ W (sI (u % 16))).map fun r => (-1 : ℤ) ^ vf r 0 * ((vf r 1 : ℤ) * psJ dg (vf cp) (swL W 0) M.card M'.card b (sI i).toFinset (sI j).toFinset r.tail.tail)).sum else 0
  beta_reduce at r1
  have r2 : ∀ U ∈ range 16, ∀ s ∈ range 2, (-1 : ℤ) ^ s * (∑ i ∈ range 16, ∑ j ∈ range 16, if uix i j = 16 * s + U then
      ((CBJ W (sI U)).map fun r => (-1 : ℤ) ^ vf r 0 * ((vf r 1 : ℤ) * psJ dg (vf cp) (swL W 0) M.card M'.card b (sI i).toFinset (sI j).toFinset r.tail.tail)).sum else 0) =
      (-1 : ℤ) ^ ((16 * s + U) / 16) * ∑ i ∈ range 16, ∑ j ∈ range 16, if uix i j = 16 * s + U then
      ((CBJ W (sI ((16 * s + U) % 16))).map fun r => (-1 : ℤ) ^ vf r 0 * ((vf r 1 : ℤ) * psJ dg (vf cp) (swL W 0) M.card M'.card b (sI i).toFinset (sI j).toFinset r.tail.tail)).sum else 0 := fun U hU s _ => by
    have := mem_range.mp hU
    rw [show (16 * s + U) / 16 = s by omega, show (16 * s + U) % 16 = U by omega]
  rw [sum_congr rfl fun U hU => sum_congr rfl (r2 U hU), r1, jt_sem (c := vf cp) h.le dj W, hb, sI_sum]
  simp only [mul_sum (s := range 16)]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_comm, sI_sum]
  refine sum_congr rfl fun j hj => ?_
  obtain ⟨u1, u2, u3⟩ := uix_ok i (mem_range.mp hi) j (mem_range.mp hj)
  simp only [mul_ite, mul_zero]
  rw [sum_ite_eq, if_pos (mem_range.mpr u1), u3, ← neg_one_pow_eq_pow_mod_two, u2, CBJ_ok W (sI (uix i j % 16)) (psJ dg (vf cp) (swL W 0) M.card M'.card b (sI i).toFinset (sI j).toFinset)]
end
/-! ### Faster sums over the terms -/
def PIg : List (List (List ℕ)) := tab 32 fun u => tab 16 fun j => fm (fun i => cond (Nat.beq (uix i j) u) [i] []) (List.range 16)
/-- `acc + Σ q_j g_j`. -/
def zdJ (q : List ℕ) : List ℕ → ℕ → ℕ := List.rec (motive := fun _ => List ℕ → ℕ → ℕ) (fun _ acc => acc) (fun x _ ih g acc => fN (Nat.add acc (Nat.mul x (get 0 g 0))) (ih (List.tail g))) q
/-- Subsets of `U`. -/
def sbU (U : ℕ) : List ℕ := fm (fun j => cond (Nat.beq (Nat.lor j U) U) [j] []) (List.range 16)
/-- `[R]`; for sign `s` and `a`: own parts of the first owner that go with `j`; for `a'`: the own parts. -/
def prJ (A : ℕ) (PI : List (List (List ℕ))) (t : List (List ℕ)) : List (List ℕ) := fL (get [] t 0) fun h => fL (sbU (get 0 h 3)) fun J => [get 0 h 2] :: app
  (fm (fun s => fLL (get [] PI (Nat.add (Nat.mul 16 (Nat.mod (Nat.add s (get 0 h 0)) 2)) (get 0 h 3))) fun P => tab A fun a => fL (mp (fun l => get 0 l a) (List.tail t)) fun g => mp (fun j => Nat.mul (get 0 h 1) (an (get 0 g) (get [] P j) 0)) J) (List.range 2))
  (tab A fun a => mp (fun j => get 0 (get [] t (Nat.succ j)) a) J)
/-- Terms with equal weight left together. -/
def inG (t : List (List ℕ)) (L : T4) : T4 := List.rec (motive := fun _ => T4) [[[get [] t 0], t]]
  (fun g l ih => cond (Nat.beq (get 0 (get [] (get [] g 0) 0) 0) (get 0 (get [] t 0) 0)) ((get [] g 0 :: t :: List.tail g) :: l) (g :: ih)) L
def GPJ (K : List (List (List ℕ))) : T4 := List.rec (motive := fun _ => T4) [] (fun t _ ih => inG t ih) K
def lF (A : ℕ) (Γ : T4) (a a' s : ℕ) : List (List ℕ) := mp (fun g => [an (fun t => zdJ (get [] t (Nat.succ (Nat.add (Nat.mul A s) a))) (get [] t (Nat.succ (Nat.add (Nat.mul A 2) a'))) 0) (List.tail g) 0, get 0 (get [] (get [] g 0) 0) 0]) Γ
theorem zdJ_eq (q g : List ℕ) (acc : ℕ) : zdJ q g acc = acc + ∑ j ∈ range q.length, vf q j * vf g j := by
  induction q generalizing g acc with
  | nil => rfl
  | cons x q ih =>
    change fN (acc + x * vf g 0) (zdJ q g.tail) = _
    rw [fN_eq, ih, List.length_cons, sum_range_succ', add_assoc]
    congr 1
    rw [add_comm]
    congr 1
    exact sum_congr rfl fun j _ => by rw [tail_get]; rfl
theorem zdJ_mp (f g : ℕ → ℕ) (J : List ℕ) (acc : ℕ) : zdJ (mp f J) (mp g J) acc = acc + (J.map fun j => f j * g j).sum := by
  induction J generalizing acc with
  | nil => rfl
  | cons j J ih =>
    change fN (acc + f j * g j) (zdJ (mp f J) (mp g J)) = _
    rw [fN_eq, ih, List.map_cons, List.sum_cons, add_assoc]
/-- Sum over the groups. -/
noncomputable def gvJ (Γ : T4) (f : List (List ℕ) → ℕ) (b : ℕ) : ℕ := (Γ.map fun g => (g.tail.map f).sum * vf (get [] (get [] g 0) 0) 0 ^ b).sum
theorem inG_ok (t : List (List ℕ)) (L : T4) (hL : ∀ g ∈ L, g ≠ []) (f : List (List ℕ) → ℕ) (b : ℕ) : gvJ (inG t L) f b = f t * vf (get [] t 0) 0 ^ b + gvJ L f b ∧ ∀ g ∈ inG t L, g ≠ [] := by
  induction L with
  | nil => exact ⟨by simp [inG, gvJ, get_eq], fun g hg => by rw [List.mem_singleton.mp hg]; simp⟩
  | cons g l ih =>
    obtain ⟨i1, i2⟩ := ih fun g hg => hL g (List.mem_cons_of_mem _ hg)
    change gvJ (cond (Nat.beq (get 0 (get [] (get [] g 0) 0) 0) (get 0 (get [] t 0) 0)) ((get [] g 0 :: t :: List.tail g) :: l) (g :: inG t l)) f b = _ ∧ ∀ g' ∈ cond (Nat.beq (get 0 (get [] (get [] g 0) 0) 0) (get 0 (get [] t 0) 0)) ((get [] g 0 :: t :: List.tail g) :: l) (g :: inG t l), g' ≠ []
    rw [cond_beq]
    have q : ∀ x m, gvJ (x :: m) f b = (x.tail.map f).sum * vf (get [] (get [] x 0) 0) 0 ^ b + gvJ m f b := fun x m => by unfold gvJ; rw [List.map_cons, List.sum_cons]
    split_ifs with c
    · refine ⟨?_, fun g' hg => ?_⟩
      · rw [q, q]
        change (List.map f (t :: g.tail)).sum * vf (get [] (get [] g 0) 0) 0 ^ b + _ = _
        rw [List.map_cons, List.sum_cons, c]; ring
      · rcases List.mem_cons.mp hg with rfl | hg
        · simp
        · exact hL g' (List.mem_cons_of_mem _ hg)
    · refine ⟨by rw [q, q, i1]; ring, fun g' hg => ?_⟩
      rcases List.mem_cons.mp hg with rfl | hg
      exacts [hL _ List.mem_cons_self, i2 g' hg]
theorem GPJ_ok (K : List (List (List ℕ))) (f : List (List ℕ) → ℕ) (b : ℕ) : gvJ (GPJ K) f b = (K.map fun t => f t * vf (get [] t 0) 0 ^ b).sum ∧ ∀ g ∈ GPJ K, g ≠ [] := by
  induction K with
  | nil => exact ⟨rfl, fun g hg => by simp [GPJ] at hg⟩
  | cons t K ih =>
    obtain ⟨a1, a2⟩ := inG_ok t (GPJ K) ih.2 f b
    exact ⟨a1.trans (by rw [ih.1, List.map_cons, List.sum_cons]), a2⟩
theorem app_get {α : Type} (d : α) (l m : List α) (i : ℕ) : get d (app l m) i = if i < l.length then get d l i else get d m (i - l.length) := by
  rw [app_eq, get_eq, get_eq, get_eq]
  split_ifs with h
  · exact List.getD_append _ _ _ _ h
  · exact List.getD_append_right _ _ _ _ (by omega)
theorem prJ_ok {A a a' s : ℕ} (ha : a < A) (ha' : a' < A) (hs : s < 2) (t : List (List ℕ)) (ht : t.length = 17) (hU : vf (get [] t 0) 3 < 16) :
    zdJ (get [] (prJ A PIg t) (Nat.succ (Nat.add (Nat.mul A s) a))) (get [] (prJ A PIg t) (Nat.succ (Nat.add (Nat.mul A 2) a'))) 0 =
      vf (get [] t 0) 1 * ((get [] PRg (16 * ((s + vf (get [] t 0) 0) % 2) + vf (get [] t 0) 3)).map fun ij => vf (get [] t (vf ij 0 + 1)) a * vf (get [] t (vf ij 1 + 1)) a').sum := by
  have tl : t.tail.length = 16 := by rw [List.length_tail, ht]
  have g0 : ∀ (a i : ℕ), i < 16 → vf (mp (fun l => get 0 l a) t.tail) i = vf (get [] t (i + 1)) a := fun a i hi => by
    rw [get_mp [] 0 _ _ (by omega)]; cases t <;> rfl
  have fl : ∀ (f : ℕ → List (List ℕ)), (∀ s, (f s).length = A) → ∀ s < 2, ∀ a < A, get [] (fm f (List.range 2)) (A * s + a) = get [] (f s) a ∧ (fm f (List.range 2)).length = A * 2 := fun f hf s hs a ha => by
    have e : fm f (List.range 2) = f 0 ++ f 1 := by rw [fm_eq]; simp [List.range_succ]
    rw [e, List.length_append, hf, hf, get_eq, get_eq]
    refine ⟨?_, by ring⟩
    have : s = 0 ∨ s = 1 := by omega
    rcases this with rfl | rfl
    · rw [mul_zero, zero_add, List.getD_append _ _ _ _ (by rw [hf]; exact ha)]
    · rw [List.getD_append_right _ _ _ _ (by rw [hf]; omega), hf]; congr 1; omega
  have tb : ∀ {f : ℕ → List ℕ}, (tab A f).length = A := by simp [tab, mp_eq]
  generalize hh : get [] t 0 = h at *
  have u32 : 16 * ((s + vf h 0) % 2) + vf h 3 < 32 := by omega
  generalize hu : 16 * ((s + vf h 0) % 2) + vf h 3 = u at *
  unfold prJ
  rw [hh]
  simp only [fLL_eq, fL_eq]
  change zdJ (get [] (app _ _) (A * s + a)) (get [] (app _ _) (A * 2 + a')) 0 = _
  obtain ⟨f1, f2⟩ := fl (fun s => tab A fun a => mp (fun j => Nat.mul (get 0 h 1) (an (get 0 (mp (fun l => get 0 l a) t.tail)) (get [] (get [] PIg (Nat.add (Nat.mul 16 (Nat.mod (Nat.add s (get 0 h 0)) 2)) (get 0 h 3))) j) 0)) (sbU (get 0 h 3))) (fun _ => tb) s hs a ha
  rw [app_get, app_get, f2, if_pos (by nlinarith), if_neg (by omega), f1, Nat.add_sub_cancel_left, get_tab [] _ ha, get_tab [] _ ha']
  change zdJ (mp (fun j => Nat.mul (get 0 h 1) (an _ (get [] (get [] PIg (16 * ((s + vf h 0) % 2) + vf h 3)) j) 0)) _) _ 0 = _
  rw [hu, zdJ_mp, zero_add]
  have sU : ∀ f : ℕ → ℕ, ((sbU (vf h 3)).map f).sum = ∑ j ∈ range 16, if Nat.lor j (vf h 3) = vf h 3 then f j else 0 := fun f => by
    unfold sbU
    rw [fm_eq, flat_sum, sumR]
    exact sum_congr rfl fun j _ => by rw [cond_beq]; split_ifs <;> simp
  rw [sU]
  zify
  rw [List.map_map, show (Nat.cast ∘ fun ij => vf (get [] t (vf ij 0 + 1)) a * vf (get [] t (vf ij 1 + 1)) a' : List ℕ → ℤ) = fun ij => (vf (get [] t (vf ij 0 + 1)) a : ℤ) * vf (get [] t (vf ij 1 + 1)) a' from funext fun _ => Nat.cast_mul _ _,
    PR_sum (fun i j => (vf (get [] t (i + 1)) a : ℤ) * vf (get [] t (j + 1)) a') u32, sum_comm, mul_sum]
  refine sum_congr rfl fun j hj => ?_
  have hj := mem_range.mp hj
  by_cases c : Nat.lor j (vf h 3) = vf h 3
  · rw [if_pos (congrArg _ c), an_eq, zero_add]
    unfold PIg
    rw [get_tab [] _ u32, get_tab [] _ hj, Nat.mul_eq, Nat.cast_mul, Nat.cast_list_sum, List.map_map, fm_eq, flat_sum, sumR, mul_assoc, sum_mul]
    congr 1
    refine sum_congr rfl fun i hi => ?_
    rw [cond_beq]
    split_ifs
    · rw [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]; simp only [Function.comp]; rw [g0 a i (mem_range.mp hi)]
    · simp
  · rw [if_neg fun h => c (by exact_mod_cast h)]; symm
    refine mul_eq_zero_of_right _ (sum_eq_zero fun i hi => if_neg fun e => c ?_)
    have := (lor_ok i (mem_range.mp hi) j hj).2
    rwa [e, show u % 16 = vf h 3 by omega] at this
/-- The fast rows have the same value. -/
theorem lF_ok {A a a' s : ℕ} (ha : a < A) (ha' : a' < A) (hs : s < 2) (K : List (List (List ℕ))) (hK : ∀ t ∈ K, t.length = 17 ∧ vf (get [] t 0) 3 < 16) (b : ℕ) :
    vJ (lF A (GPJ (mp (prJ A PIg) K)) a a' s) b = vJ (lJ PRg K a a' s) b := by
  unfold vJ lF lJ
  rw [an_eq, an_eq]
  congr 1
  generalize hΓ : GPJ (mp (prJ A PIg) K) = Γ
  rw [mp_eq, mp_eq, List.map_map, List.map_map]
  subst hΓ
  have e := (GPJ_ok (mp (prJ A PIg) K) (fun t => zdJ (get [] t (Nat.succ (Nat.add (Nat.mul A s) a))) (get [] t (Nat.succ (Nat.add (Nat.mul A 2) a'))) 0) b).1
  unfold gvJ at e
  refine Eq.trans ?_ (e.trans ?_)
  · refine congrArg List.sum (List.map_congr_left fun g _ => ?_)
    simp only [Function.comp, an_eq, zero_add]; rfl
  · rw [mp_eq, List.map_map]
    refine congrArg List.sum (List.map_congr_left fun t ht => ?_)
    simp only [Function.comp, fL_eq]
    rw [prJ_ok ha ha' hs t (hK t ht).1 (hK t ht).2, an_eq, zero_add]
    have : vf (get [] (prJ A PIg t) 0) 0 = vf (get [] t 0) 2 := by unfold prJ; rw [fL_eq, fL_eq]; rfl
    rw [this]; rfl
theorem KJ_len (A : ℕ) (G : List (List (List ℕ))) (W : List ℕ) : ∀ t ∈ KJ A G W, t.length = 17 ∧ vf (get [] t 0) 3 < 16 := by
  intro t ht
  unfold KJ at ht
  rw [fL_eq, fm_eq] at ht
  obtain ⟨U, hU, ht⟩ := List.mem_flatMap.mp ht
  rw [mp_eq] at ht
  obtain ⟨r, -, rfl⟩ := List.mem_map.mp ht
  unfold tJ; rw [fL_eq]
  exact ⟨by simp [tab, mp_eq], List.mem_range.mp hU⟩
def f4 {β : Type} (l : T4) : (T4 → β) → β :=
  List.rec (motive := fun _ => (T4 → β) → β) (fun k => k []) (fun a _ ih k => fL3 a fun a => ih fun l => k (a :: l)) l
theorem f4_eq {β : Type} (l : T4) (k : T4 → β) : f4 l k = k l := by
  induction l generalizing k with
  | nil => rfl
  | cons a l ih => exact (fL3_eq _ _).trans (ih _)
/-- Two owners: `T[a][a'][b]` for `a' ≤ a < A` own and `b < n` other signatures. -/
def chJ (As : List ℕ) (A n q c B P Q : ℕ) (W : List ℕ) (PI G : List (List (List ℕ))) (T : List (List (List ℕ))) : Bool := fL (mk W 16 B 1) fun W' => cond (ok0 (Nat.mul 2 A) c q B 0 W)
  (fL3 (KJ A G W') fun K => fL3 (mp (prJ A PI) K) fun K => f4 (GPJ K) fun Γ => al (fun a => al (fun a' => fLL (lF A Γ a a' 0) fun l0 => fLL (lF A Γ a a' 1) fun l1 => al (fun b => fN (Nat.sub (vJ l0 b) (vJ l1 b)) fun N => fN (Nat.mul (Nat.pow c (Nat.add (Nat.add a a') 2)) (Nat.pow 16384 (Nat.add (Nat.add a a') b))) fun D =>
    ck1 B P D (Nat.succ (Nat.add (Nat.add a a') b)) Q N (get 0 (get [] (get [] T a) a') b)) (cols n q (Nat.add a a'))) (List.range (Nat.succ a))) As) false
def gnJ (A n q c B P Q : ℕ) (W : List ℕ) (PI G : List (List (List ℕ))) : List (List (List ℕ)) :=
  let W' := mk W 16 B 1; let Γ := GPJ (mp (prJ A PI) (KJ A G W'))
  (List.range A).map fun a => (List.range (a + 1)).map fun a' => let l0 := lF A Γ a a' 0; let l1 := lF A Γ a a' 1; (cols n q (a + a')).map fun b => pk1 B P (c ^ (a + a' + 2) * 16384 ^ (a + a' + b)) (a + a' + b + 1) Q (vJ l0 b - vJ l1 b)
section
attribute [local instance 10] Classical.propDecidable
variable {V : Type} [Fintype V] {dg : V → ℕ → ℕ} {cp : List ℕ} {NT : T4} (h : CdOk dg cp NT)
include h
/-- **Two owners of one group.** -/
theorem lawJ {As : List ℕ} {A n q B P Q : ℕ} {W : List ℕ} {T PI G : List (List (List ℕ))} (hR : PIg = PI) (hG : grT NT cp 1 = G) (ck : chJ As A n q (Fintype.card V) B P Q W PI G T = true)
    {Z : Type} [Fintype Z] [DecidableEq Z] {M M' : Finset Z} (dj : Disjoint M M') (hs : Fintype.card Z ≤ q) (hm : M.card ∈ As) (ha : M.card < A) (ha' : M'.card ≤ M.card) (hb : Fintype.card Z - M.card - M'.card < n) {x : ℕ} (hx : x ≤ Fintype.card Z) :
    (∑ r : Z → Lf, if ht 0 r = x then c1 dg M 0 r * c1 dg M' 0 r * ∏ i, (wf W (r i) : ℤ) else 0) * Q ≤
      ((get 0 (get [] (get [] T M.card) M'.card) (Fintype.card Z - M.card - M'.card) / P ^ x % P : ℕ) : ℤ) * ((Fintype.card V : ℤ) ^ (M.card + M'.card + 2) * 16384 ^ Fintype.card Z) := by
  subst hR; subst hG
  have Ms : M.card + M'.card ≤ Fintype.card Z := by rw [← card_union_of_disjoint dj]; exact card_le_univ _
  have n0 : ∀ r : Z → Lf, 0 ≤ c1 dg M 0 r * c1 dg M' 0 r := fun r => mul_nonneg (c1_nonneg M 0 r) (c1_nonneg M' 0 r)
  have le : ∀ r : Z → Lf, c1 dg M 0 r * c1 dg M' 0 r ≤ (Fintype.card V : ℤ) ^ (M.card + M'.card + 2) := fun r =>
    (mul_le_mul (c1_le M 0 r) (c1_le M' 0 r) (c1_nonneg M' 0 r) (by positivity)).trans_eq (by ring)
  unfold chJ at ck
  rw [fL_eq] at ck
  obtain ⟨c0, ck⟩ := cnd ck
  obtain ⟨w0, w1, c0⟩ := ok0_w c0
  rw [fL3_eq, fL3_eq, f4_eq] at ck
  have c3 := al_ok (al_ok ck M.card hm) M'.card (List.mem_range.mpr (Nat.lt_succ_of_le ha'))
  rw [fLL_eq, fLL_eq] at c3
  have c3 := al_ok c3 (Fintype.card Z - M.card - M'.card) (cols_mem hb (by simp only [Nat.add_eq]; omega))
  rw [fN_eq, fN_eq, lF_ok ha (lt_of_le_of_lt ha' ha) (by norm_num) _ (KJ_len _ _ _), lF_ok ha (lt_of_le_of_lt ha' ha) (by norm_num) _ (KJ_len _ _ _)] at c3
  have t := vJ_ok h dj ha (lt_of_le_of_lt ha' ha) (mk W 16 B 1)
  have t0 : 0 ≤ ∑ r : Z → Lf, c1 dg M 0 r * c1 dg M' 0 r * ∏ i, (wf (mk W 16 B 1) (r i) : ℤ) := sum_nonneg fun r _ => mul_nonneg (n0 r) (prod_nonneg fun i _ => by positivity)
  have ms : Nat.add (Nat.add M.card M'.card) (Fintype.card Z - M.card - M'.card) = Fintype.card Z := by simp only [Nat.add_eq]; omega
  rw [ms] at c3
  generalize vJ (lJ PRg (KJ A (grT NT cp 1) (mk W 16 B 1)) M.card M'.card 0) (Fintype.card Z - M.card - M'.card) = N0 at t c3
  generalize vJ (lJ PRg (KJ A (grT NT cp 1) (mk W 16 B 1)) M.card M'.card 1) (Fintype.card Z - M.card - M'.card) = N1 at t c3
  have t : ((Nat.sub N0 N1 : ℕ) : ℤ) = ∑ r : Z → Lf, c1 dg M 0 r * c1 dg M' 0 r * ∏ i, (wf (mk W 16 B 1) (r i) : ℤ) := by rw [Nat.sub_eq]; omega
  have k := ck1_ok c3 x (Nat.lt_succ_of_le hx)
  have g : ∀ r : Z → Lf, (((c1 dg M 0 r * c1 dg M' 0 r).toNat : ℕ) : ℤ) = c1 dg M 0 r * c1 dg M' 0 r := fun r => Int.toNat_of_nonneg (n0 r)
  rw [mul_comm Q, ← mul_assoc, slot1 W w0 (G := Fintype.card V ^ (M.card + M'.card + 2)) (fun r => (c1 dg M 0 r * c1 dg M' 0 r).toNat) (fun r => by have := le r; zify; rw [g]; exact this)
    (ok0_ok c0 (Nat.pow_le_pow_right (Nat.le_of_ble_eq_true (cnd (cnd c0).2).1) (by simp only [Nat.mul_eq]; omega)) hs) (by zify; rw [t]; exact sum_congr rfl fun r _ => by rw [g])] at k
  have k : ((_ : ℕ) : ℤ) ≤ ((_ : ℕ) : ℤ) := Int.ofNat_le.mpr k
  refine Eq.trans_le ?_ (k.trans_eq ?_)
  · push_cast; congr 1; exact sum_congr rfl fun r _ => by split_ifs; exacts [by rw [g], rfl]
  · simp only [Nat.mul_eq, Nat.pow_eq, Nat.add_eq]; push_cast; rfl
end
end P512G
/-! # Two owners: sums of the terms by `U` as separate literals -/
namespace P512G
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option maxRecDepth 100000
open Finset
local notation "vf" => get (0 : ℕ)
def KU (A : ℕ) (G : List (List (List ℕ))) (W S : List ℕ) (U : ℕ) : List (List (List ℕ)) := mp (tJ A G S U) (fL (sI U) fun As => CBJ W As)
/-- Rows of `U` for `a`, `a'`, sign `s` at `[a][2 a' + s]`. -/
def exJ (A B : ℕ) (PI G : List (List (List ℕ))) (W : List ℕ) (U : ℕ) : T4 := fL (mk W 16 B 1) fun W => fL (swL W 0) fun S => fL3 (KU A G W S U) fun K => fL3 (mp (prJ A PI) K) fun K => f4 (GPJ K) fun Γ =>
  tab A fun a => tab (Nat.mul 2 (Nat.succ a)) fun m => lF A Γ a (Nat.div m 2) (Nat.mod m 2)
def vX (XX : List T4) (a a' s b : ℕ) : ℕ := an (fun X => vJ (get [] (get [] X a) (Nat.add (Nat.mul 2 a') s)) b) XX 0
def chX (A n q c B P Q : ℕ) (W : List ℕ) (XX : List T4) (T : List (List (List ℕ))) : Bool := cond (ok0 (Nat.mul 2 A) c q B 0 W)
  (al (fun a => al (fun a' => al (fun b => fN (Nat.sub (vX XX a a' 0 b) (vX XX a a' 1 b)) fun N => fN (Nat.mul (Nat.pow c (Nat.add (Nat.add a a') 2)) (Nat.pow 16384 (Nat.add (Nat.add a a') b))) fun D =>
    ck1 B P D (Nat.succ (Nat.add (Nat.add a a') b)) Q N (get 0 (get [] (get [] T a) a') b)) (cols n q (Nat.add a a'))) (List.range (Nat.succ a))) (List.range A)) false
theorem KU_len (A : ℕ) (G : List (List (List ℕ))) (W S : List ℕ) {U : ℕ} (hU : U < 16) : ∀ t ∈ KU A G W S U, t.length = 17 ∧ vf (get [] t 0) 3 < 16 := by
  intro t ht
  unfold KU at ht
  rw [mp_eq] at ht
  obtain ⟨r, -, rfl⟩ := List.mem_map.mp ht
  unfold tJ; rw [fL_eq]
  exact ⟨by simp [tab, mp_eq], hU⟩
theorem vX_ok {A B a a' s : ℕ} {G : List (List (List ℕ))} {W : List ℕ} {XX : List T4} (ha : a < A) (ha' : a' ≤ a) (hs : s < 2) (hX : ∀ U < 16, exJ A B PIg G W U = get [] XX U) (hl : XX.length = 16) (b : ℕ) :
    vX XX a a' s b = vJ (lJ PRg (KJ A G (mk W 16 B 1)) a a' s) b := by
  have ap : ∀ K, vJ (lJ PRg K a a' s) b = (K.map fun t => vJ (lJ PRg [t] a a' s) b).sum := fun K => by
    have q : ∀ t, vJ (lJ PRg [t] a a' s) b = _ := fun t => by unfold vJ lJ; rw [an_eq, zero_add, mp_eq, List.map_cons, List.map_nil, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    simp only [q]
    unfold vJ lJ; rw [an_eq, zero_add, mp_eq, List.map_map]; rfl
  rw [ap]
  unfold KJ
  rw [fL_eq, fm_eq, flat_sum]
  unfold vX
  rw [an_eq, zero_add, map_ix ([] : T4) XX hl]
  refine congrArg List.sum (List.map_congr_left fun U hU => ?_)
  have hU := List.mem_range.mp hU
  rw [← hX U hU]
  unfold exJ
  rw [fL_eq, fL_eq, fL3_eq, fL3_eq, f4_eq, get_tab [] _ ha, get_tab [] _ (by simp only [Nat.mul_eq, Nat.add_eq]; omega), show Nat.div (Nat.add (Nat.mul 2 a') s) 2 = a' by change (2 * a' + s) / 2 = a'; omega,
    show Nat.mod (Nat.add (Nat.mul 2 a') s) 2 = s by change (2 * a' + s) % 2 = s; omega, lF_ok ha (lt_of_le_of_lt ha' ha) hs _ (KU_len _ _ _ _ hU), ap]
  rfl
section
attribute [local instance 10] Classical.propDecidable
variable {V : Type} [Fintype V] {dg : V → ℕ → ℕ} {cp : List ℕ} {NT : T4} (h : CdOk dg cp NT)
include h
/-- **Two owners of one group**, sums of the terms by `U` given. -/
theorem lawX {A n q B P Q : ℕ} {W : List ℕ} {T PI G : List (List (List ℕ))} (hR : PIg = PI) (hG : grT NT cp 1 = G) {XX : List T4} (hX : ∀ U < 16, exJ A B PI G W U = get [] XX U) (hl : XX.length = 16) (ck : chX A n q (Fintype.card V) B P Q W XX T = true)
    {Z : Type} [Fintype Z] [DecidableEq Z] {M M' : Finset Z} (dj : Disjoint M M') (hs : Fintype.card Z ≤ q) (ha : M.card < A) (ha' : M'.card ≤ M.card) (hb : Fintype.card Z - M.card - M'.card < n) {x : ℕ} (hx : x ≤ Fintype.card Z) :
    (∑ r : Z → Lf, if ht 0 r = x then c1 dg M 0 r * c1 dg M' 0 r * ∏ i, (wf W (r i) : ℤ) else 0) * Q ≤
      ((get 0 (get [] (get [] T M.card) M'.card) (Fintype.card Z - M.card - M'.card) / P ^ x % P : ℕ) : ℤ) * ((Fintype.card V : ℤ) ^ (M.card + M'.card + 2) * 16384 ^ Fintype.card Z) := by
  subst hR; subst hG
  have Ms : M.card + M'.card ≤ Fintype.card Z := by rw [← card_union_of_disjoint dj]; exact card_le_univ _
  have n0 : ∀ r : Z → Lf, 0 ≤ c1 dg M 0 r * c1 dg M' 0 r := fun r => mul_nonneg (c1_nonneg M 0 r) (c1_nonneg M' 0 r)
  have le : ∀ r : Z → Lf, c1 dg M 0 r * c1 dg M' 0 r ≤ (Fintype.card V : ℤ) ^ (M.card + M'.card + 2) := fun r =>
    (mul_le_mul (c1_le M 0 r) (c1_le M' 0 r) (c1_nonneg M' 0 r) (by positivity)).trans_eq (by ring)
  unfold chX at ck
  obtain ⟨c0, ck⟩ := cnd ck
  obtain ⟨w0, w1, c0⟩ := ok0_w c0
  have c3 := al_ok (al_ok ck M.card (List.mem_range.mpr ha)) M'.card (List.mem_range.mpr (Nat.lt_succ_of_le ha'))
  have c3 := al_ok c3 (Fintype.card Z - M.card - M'.card) (cols_mem hb (by simp only [Nat.add_eq]; omega))
  have hs' : ∀ s < 2, ∀ b, vX XX M.card M'.card s b = vJ (lJ PRg (KJ A (grT NT cp 1) (mk W 16 B 1)) M.card M'.card s) b := fun s hs b => vX_ok ha ha' hs hX hl b
  rw [fN_eq, fN_eq, hs' 0 (by norm_num), hs' 1 (by norm_num)] at c3
  have t := vJ_ok h dj ha (lt_of_le_of_lt ha' ha) (mk W 16 B 1)
  have t0 : 0 ≤ ∑ r : Z → Lf, c1 dg M 0 r * c1 dg M' 0 r * ∏ i, (wf (mk W 16 B 1) (r i) : ℤ) := sum_nonneg fun r _ => mul_nonneg (n0 r) (prod_nonneg fun i _ => by positivity)
  have ms : Nat.add (Nat.add M.card M'.card) (Fintype.card Z - M.card - M'.card) = Fintype.card Z := by simp only [Nat.add_eq]; omega
  rw [ms] at c3
  generalize vJ (lJ PRg (KJ A (grT NT cp 1) (mk W 16 B 1)) M.card M'.card 0) (Fintype.card Z - M.card - M'.card) = N0 at t c3
  generalize vJ (lJ PRg (KJ A (grT NT cp 1) (mk W 16 B 1)) M.card M'.card 1) (Fintype.card Z - M.card - M'.card) = N1 at t c3
  have t : ((Nat.sub N0 N1 : ℕ) : ℤ) = ∑ r : Z → Lf, c1 dg M 0 r * c1 dg M' 0 r * ∏ i, (wf (mk W 16 B 1) (r i) : ℤ) := by rw [Nat.sub_eq]; omega
  have k := ck1_ok c3 x (Nat.lt_succ_of_le hx)
  have g : ∀ r : Z → Lf, (((c1 dg M 0 r * c1 dg M' 0 r).toNat : ℕ) : ℤ) = c1 dg M 0 r * c1 dg M' 0 r := fun r => Int.toNat_of_nonneg (n0 r)
  rw [mul_comm Q, ← mul_assoc, slot1 W w0 (G := Fintype.card V ^ (M.card + M'.card + 2)) (fun r => (c1 dg M 0 r * c1 dg M' 0 r).toNat) (fun r => by have := le r; zify; rw [g]; exact this)
    (ok0_ok c0 (Nat.pow_le_pow_right (Nat.le_of_ble_eq_true (cnd (cnd c0).2).1) (by simp only [Nat.mul_eq]; omega)) hs) (by zify; rw [t]; exact sum_congr rfl fun r _ => by rw [g])] at k
  have k : ((_ : ℕ) : ℤ) ≤ ((_ : ℕ) : ℤ) := Int.ofNat_le.mpr k
  refine Eq.trans_le ?_ (k.trans_eq ?_)
  · push_cast; congr 1; exact sum_congr rfl fun r _ => by split_ifs; exacts [by rw [g], rfl]
  · simp only [Nat.mul_eq, Nat.pow_eq, Nat.add_eq]; push_cast; rfl
end
end P512G
