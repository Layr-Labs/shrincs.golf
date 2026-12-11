import ShrincsGolfCandidate.S2795.PairED
set_option Elab.async false
/-! # Grids and final forms (`PairEF.lean`) -/
/-! Grids for one target leaf: code (4,6,8,8) and (6,7,7,4), one word and two words. -/
namespace P512G
set_option maxRecDepth 1000000
clit B560 := 2 ^ 560 + 1
clit R01 := grT N0 [4, 6, 8, 8] 1
theorem R01_eq : grT N0 [4, 6, 8, 8] 1 = R01 := e3_eq _ _ (by decide +kernel)
clit R02 := grT N0 [4, 6, 8, 8] 2
theorem R02_eq : grT N0 [4, 6, 8, 8] 2 = R02 := e3_eq _ _ (by decide +kernel)
clit R11 := grT N1 [6, 7, 7, 4] 1
theorem R11_eq : grT N1 [6, 7, 7, 4] 1 = R11 := e3_eq _ _ (by decide +kernel)
clit R12 := grT N1 [6, 7, 7, 4] 2
theorem R12_eq : grT N1 [6, 7, 7, 4] 2 = R12 := e3_eq _ _ (by decide +kernel)
end P512G
namespace P512G
set_option maxRecDepth 1000000
clit PI := PIg
theorem PI_eq : PIg = PI := e3_eq _ _ (by decide +kernel)
end P512G
/-! # The statements of rounds 0 and 1 from checked tables -/
namespace P512G
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option maxRecDepth 100000
open ShrincsGolfCandidate.M167_2832.OccFirewall (umean umean_const umean_mono umean_nonneg)
open P512S
open Finset
theorem sZ_aut (e l : Lf) : Aut (sZ e l) := sg_aut _ _ l
theorem sA_aut (e l : Lf) : Aut (sA e l) := sg_aut _ _ l
/-! ### Weights -/
theorem mdE (a b : ℕ) : Nat.mod a b = a % b := rfl
theorem wt_sZ {e l : Lf} {k t v : ℕ} {ke τ ν : ℚ} (hk : ke ≤ k / 1024) (ht : τ ≤ t / 1024) (hv : ν ≤ v / 1024) (x : Lf) : P512S.wt e ke τ ν (dx l (sZ e l x)) ≤ wf (wL (rZ e).val k t v) x / 1024 := by
  have e1 : dx l (sZ e l x) = lk tZ e x := by unfold sZ; rw [sg_ap, dx_dx]
  obtain ⟨c1, c2, c3⟩ := (tZ_ok.2 e).2.2 x
  rw [e1]
  unfold P512S.wt wf wL
  rw [get_tab 0 _ x.2]
  simp only [cond_beq, mdE]
  by_cases h0 : x = 0
  · rw [if_pos (c3.mpr h0), if_pos (by rw [h0]; rfl)]; norm_num
  rw [if_neg fun h => h0 (c3.mp h), if_neg (show ¬x.val = 0 from fun h => h0 (Fin.ext h))]
  by_cases h1 : x = rZ e
  · rw [if_pos (c2.mpr h1), if_pos (by rw [h1])]; exact hk
  rw [if_neg fun h => h1 (c2.mp h), if_neg fun h => h1 (Fin.ext h)]
  by_cases h2 : x.val % 4 = 0 ∨ x.val % 4 = (rZ e).val % 4
  · rw [if_pos (c1.mpr h2)]
    rcases h2 with h2 | h2
    · rw [if_pos h2]; exact ht
    · split_ifs <;> first | exact ht | exact absurd h2 ‹_›
  · rw [if_neg fun h => h2 (c1.mp h), if_neg fun h => h2 (Or.inl h), if_neg fun h => h2 (Or.inr h)]; exact hv
theorem wt_nonneg (e : Lf) {ke τ ν : ℚ} (hk : 0 ≤ ke) (ht : 0 ≤ τ) (hv : 0 ≤ ν) (d : Lf) : 0 ≤ P512S.wt e ke τ ν d := by unfold P512S.wt; split_ifs <;> first | exact zero_le_one | assumption

/-! ### Round 0 -/
/-- Entries as rationals. -/
def t3 (A : ℕ) (T : List (List ℕ)) : Tb3 := fun a b x => rd A P64 T a b x / Q40
def t4 (A : ℕ) (T : List (List ℕ)) : Tb4 := fun a b x z => rd A P64 T a b (29 * x + z) / Q40
theorem Q40_pos : 0 < Q40 := by decide
section
variable {B d : ℕ} {T : List (List ℕ)} {k t v : ℕ} {ke τ ν : ℚ}
/-- `T1OK`. -/
theorem t1_of (e : Lf) (k0 : 0 ≤ ke) (t0 : 0 ≤ τ) (v0 : 0 ≤ ν) (hk : ke ≤ k / 1024) (ht : τ ≤ t / 1024) (hv : ν ≤ v / 1024) (ck : chO 10 29 28 255 1 B P64 Q40 (wL (rZ e).val k t v) R01 T = true) :
    T1OK 28 (P512S.wt e ke τ ν) (t3 10 T) := fun Z _ _ M l x hq hx => by
  rw [← card0] at ck
  have := fin1 cd0 (tg1 cd0) R01_eq (by norm_num) (by rw [pow_one]) (by norm_num) (by norm_num) Q40_pos ck M hq (fun _ => by omega) hx (sZ_aut e l) (fun x => P512S.wt e ke τ ν (dx l x)) (fun x => wt_nonneg e k0 t0 v0 _)
    (wt_sZ hk ht hv) (fun r => pz0 M l r) fun r => by rw [sZ_0]; exact pz0_le M l r
  rw [sZ_0] at this; exact this
/-- `T2OK`. -/
theorem t2_of (e : Lf) (k0 : 0 ≤ ke) (t0 : 0 ≤ τ) (v0 : 0 ≤ ν) (hk : ke ≤ k / 1024) (ht : τ ≤ t / 1024) (hv : ν ≤ v / 1024) (ck : chO 10 29 28 255 2 B P64 Q40 (wL (rZ e).val k t v) R02 T = true) :
    T2OK 28 (P512S.wt e ke τ ν) (t3 10 T) := fun Z _ _ M l x hq hx => by
  rw [← card0] at ck
  have := fin1 cd0 (tg2 cd0) R02_eq le_rfl (by rw [Fintype.card_prod, pow_two]) (by norm_num) (by norm_num) Q40_pos ck M hq (fun _ => by omega) hx (sZ_aut e l) (fun x => P512S.wt e ke τ ν (dx l x)) (fun x => wt_nonneg e k0 t0 v0 _)
    (wt_sZ hk ht hv) (fun r => pz02 M l l r) fun r => by rw [sZ_0, ← cn2_mx]; exact pz02_le M l l r
  rw [sZ_0] at this; exact this
/-- `TLOK`. -/
theorem tl_of {G : List T4} {C : List (List T4)} (e : Lf) (he : rZ e ≠ 0) (hd : lv 0 (rZ e) = d) (hG : gTB N0 [4, 6, 8, 8] d = G) (hC : gTC N0 [4, 6, 8, 8] d = C) (t0 : 0 ≤ τ) (v0 : 0 ≤ ν) (ht : τ ≤ t / 1024) (hv : ν ≤ v / 1024)
    (ck : chT 10 1 28 255 B P64 Q40 (wL (rZ e).val 1024 t v) (rZ e).val d G C T = true) : TLOK 28 e (P512S.wt e 1 τ ν) (fun N x z => t4 10 T N 0 x z) := fun Z _ _ l x z hq hx => by
  rw [← card0] at ck
  have := fin2 cd0 he hd hG hC (by norm_num) (by norm_num) (by norm_num) Q40_pos ck (univ : Finset Z) hq (fun _ => by rw [card_univ]; omega) hx (sZ_aut e l) (fun x => P512S.wt e 1 τ ν (dx l x)) (fun x => wt_nonneg e zero_le_one t0 v0 _)
    (wt_sZ (by norm_num) ht hv) (fun r => pz02 univ l (dx l e) r) fun r => by rw [sZ_0, sZ_e]; exact pz02_le univ l (dx l e) r
  rw [sZ_0, sZ_e, card_univ, Nat.sub_self] at this; exact this
end

/-! ### Round 1 -/
/-- Weights of the hits of some leaves as a product. -/
theorem hs_prod {Z : Type} [Fintype Z] (l : Lf) (r : Z → Lf) (κ : ℚ) : κ ^ hs univ {l} r = ∏ i, if r i = l then κ else 1 := by
  rw [prod_ite, prod_const, prod_const_one, mul_one]; unfold hs; simp
theorem s1_ap (l x : Lf) : sg id (fun _ _ => rfl) l x = dx l x := rfl
theorem s1_0 (l : Lf) : sg id (fun _ _ => rfl) l 0 = l := by rw [s1_ap, dx_0]
theorem s1_8 (l : Lf) : sg id (fun _ _ => rfl) l 8 = l + 8 := by rw [s1_ap]; exact (dxc l 0).2.1
theorem l8 : ∀ l x : Lf, (dx l x = l ↔ x = 0) ∧ (dx l x = l + 8 ↔ x = 8) ∧ l + 8 ≠ l := by decide +kernel
section
variable {B : ℕ} {T : List (List ℕ)}
/-- Weight at a leaf: 1 at `l`, `y` at `l + 8`, `z` elsewhere. -/
def o8 (l : Lf) (y z : ℚ) (x : Lf) : ℚ := if x = l then 1 else if x = l + 8 then y else z
theorem o8_le {l : Lf} {y z : ℚ} {Y Z' : ℕ} (hy : y ≤ Y / 1024) (hz : z ≤ Z' / 1024) (x : Lf) : o8 l y z (sg id (fun _ _ => rfl) l x) ≤ wf (wY Y Z') x / 1024 := by
  rw [s1_ap]
  obtain ⟨h1, h2, -⟩ := l8 l x
  unfold o8 wf wY
  rw [get_tab 0 _ x.2]
  simp only [cond_beq]
  by_cases c : x = 0
  · rw [if_pos (h1.mpr c), if_pos (by rw [c]; rfl)]; norm_num
  rw [if_neg fun h => c (h1.mp h), if_neg (show ¬x.val = 0 from fun h => c (Fin.ext h))]
  by_cases c' : x = 8
  · rw [if_pos (h2.mpr c'), if_pos (by rw [c']; rfl)]; exact hy
  · rw [if_neg fun h => c' (h2.mp h), if_neg (show ¬x.val = 8 from fun h => c' (Fin.ext h))]; exact hz
theorem o8_nonneg (l : Lf) {y z : ℚ} (hy : 0 ≤ y) (hz : 0 ≤ z) (x : Lf) : 0 ≤ o8 l y z x := by unfold o8; split_ifs <;> first | exact zero_le_one | assumption
theorem o8_prod {Z : Type} [Fintype Z] [DecidableEq Z] (l : Lf) (y z : ℚ) (r : Z → Lf) : ∏ i, o8 l y z (r i) = y ^ hs univ {l + 8} r * z ^ (Fintype.card Z - hs univ {l} r - hs univ {l + 8} r) := by
  have e : ∀ i, o8 l y z (r i) = (if r i = l + 8 then y else 1) * if r i ≠ l ∧ r i ≠ l + 8 then z else 1 := fun i => by
    unfold o8
    by_cases c : r i = l
    · simp [c, (l8 l 0).2.2.symm]
    · by_cases c' : r i = l + 8 <;> simp [c, c', (l8 l 0).2.2]
  simp_rw [e]
  rw [prod_mul_distrib, ← hs_prod, prod_ite, prod_const, prod_const_one, mul_one]
  congr 2
  have s1 := card_filter_add_card_filter_not (s := (univ : Finset Z)) fun i => r i = l
  have s2 := card_filter_add_card_filter_not (s := univ.filter fun i => ¬r i = l) fun i => r i = l + 8
  rw [filter_filter, filter_filter] at s2
  have e1 : (univ.filter fun i => ¬r i = l ∧ r i = l + 8) = univ.filter fun i => r i = l + 8 := filter_congr fun i _ => ⟨fun h => h.2, fun h => ⟨fun h' => (l8 l 0).2.2 (h.symm.trans h'), h⟩⟩
  rw [e1] at s2
  rw [hs_ht, hs_ht]; unfold ht
  rw [card_univ] at s1
  simp only [ne_eq]
  omega
/-- `K2OK`. -/
theorem k2_of {κ : ℚ} {K : ℕ} (k0 : 0 ≤ κ) (hκ : κ ≤ K / 1024) (ck : chO 8 29 28 255 2 B P64 Q40 (wY K 1024) R12 T = true) : K2OK 28 κ (t3 8 T) := fun Z _ _ M l x hq hx => by
  rw [← card1] at ck
  have := fin1 cd1 (tg2 cd1) R12_eq le_rfl (by rw [Fintype.card_prod, pow_two]) (by norm_num) (by norm_num) Q40_pos ck M hq (fun _ => by omega) hx (sg_aut id (fun _ _ => rfl) l) (o8 l κ 1) (o8_nonneg l k0 zero_le_one)
    (o8_le hκ (by norm_num)) (fun r => pz2 M l l r) fun r => by rw [s1_0, ← cn2_mx]; exact pz2_le M l l r
  rw [s1_0] at this
  simp only [o8_prod, one_pow, mul_one] at this; exact this
/-- `KWOK`. -/
theorem kw_of {y z : ℚ} {Y Z' : ℕ} (y0 : 0 ≤ y) (z0 : 0 ≤ z) (hy : y ≤ Y / 1024) (hz : z ≤ Z' / 1024) (ck : chO 8 29 28 255 1 B P64 Q40 (wY Y Z') R11 T = true) : KWOK 28 y z (t3 8 T) := fun Z _ _ M l x hq hx => by
  rw [← card1] at ck
  have := fin1 cd1 (tg1 cd1) R11_eq (by norm_num) (by rw [pow_one]) (by norm_num) (by norm_num) Q40_pos ck M hq (fun _ => by omega) hx (sg_aut id (fun _ _ => rfl) l) (o8 l y z) (o8_nonneg l y0 z0)
    (o8_le hy hz) (fun r => pz M l r) fun r => by rw [s1_0]; exact pz_le M l r
  rw [s1_0] at this
  refine Eq.trans_le ?_ this
  congr 1; funext r
  split_ifs with c
  · rw [o8_prod, c]
  · rfl
/-- `T8OK`. -/
theorem t8_of {G : List T4} {C : List (List T4)} (hG : gTB N1 [6, 7, 7, 4] 0 = G) (hC : gTC N1 [6, 7, 7, 4] 0 = C) {z : ℚ} {Z' : ℕ} (z0 : 0 ≤ z) (hz : z ≤ Z' / 1024) (ck : chT 8 29 28 255 B P64 Q40 (wY 1024 Z') 8 0 G C T = true) :
    T8OK 28 z (t4 8 T) := fun Z _ _ M l x y hq hx => by
  rw [← card1] at ck
  have := fin2 cd1 (e := 8) (by decide) (by decide) hG hC (by norm_num) (by norm_num) (by norm_num) Q40_pos ck M hq (fun _ => by omega) hx (sg_aut id (fun _ _ => rfl) l) (o8 l 1 z) (o8_nonneg l zero_le_one z0)
    (o8_le (by norm_num) hz) (fun r => pz2 M l (l + 8) r) fun r => by rw [s1_0, s1_8]; exact pz2_le M l (l + 8) r
  rw [s1_0, s1_8] at this
  refine Eq.trans_le ?_ this
  congr 1; funext r
  split_ifs with c
  · rw [o8_prod, c.1, c.2, one_pow, one_mul]
  · rfl

/-- Weight `κ` at `l + 8` and `m + 8`, `k` at `m`. -/
def oX (l m : Lf) (κ k : ℚ) (x : Lf) : ℚ := (if x = l + 8 then κ else 1) * (if x = m + 8 then κ else 1) * if x = m then k else 1
theorem oX_nonneg (l m : Lf) {κ k : ℚ} (h : 0 ≤ κ) (h' : 0 ≤ k) (x : Lf) : 0 ≤ oX l m κ k x := by
  unfold oX; refine mul_nonneg (mul_nonneg ?_ ?_) ?_ <;> split_ifs <;> first | exact zero_le_one | assumption
theorem oX_prod {Z : Type} [Fintype Z] (l m : Lf) (κ k : ℚ) (r : Z → Lf) : ∏ i, oX l m κ k (r i) = κ ^ (hs univ {l + 8} r + hs univ {m + 8} r) * k ^ hs univ {m} r := by
  unfold oX; rw [prod_mul_distrib, prod_mul_distrib, pow_add, hs_prod, hs_prod, hs_prod]
theorem oX_c : ∀ l m x : Lf, m ≠ l → m ≠ l + 8 → (sA (dx l m) l x = l + 8 ↔ lk tA (dx l m) x = 8) ∧ (sA (dx l m) l x = m + 8 ↔ lk tA (dx l m) x = dx (dx l m) 8) ∧ (sA (dx l m) l x = m ↔ lk tA (dx l m) x = dx l m) := fun l m x h1 h2 => by
  obtain ⟨a, b, c, -⟩ := dxc l m
  unfold sA; rw [sg_ap]
  exact ⟨by rw [← b, dx_inj], by rw [← c, dx_inj], by have := dx_inj l (lk tA (dx l m) x) (dx l m); rwa [a] at this⟩
theorem e8 : ∀ e x : Lf, e ≠ 0 → e ≠ 8 → (dx e 8 ≠ 8 ∧ dx e 8 ≠ e ∧ rA e ≠ 8 ∧ rA e ≠ 0 ∧ dx (rA e) 8 ≠ rA e ∧ (dx (rA e) 8).val = Nat.xor (rA e).val 8) := by decide +kernel
theorem oX_le {l m : Lf} (h1 : m ≠ l) (h2 : m ≠ l + 8) {κ k : ℚ} {Y K : ℕ} (hy : κ ≤ Y / 1024) (hk : k ≤ K / 1024) (x : Lf) : oX l m κ k (sA (dx l m) l x) ≤ wf (wX (rA (dx l m)).val Y K) x / 1024 := by
  obtain ⟨c1, c2, c3⟩ := oX_c l m x h1 h2
  have e0 : dx l m ≠ 0 := fun h => h1 ((dxc l m).2.2.2.1.mp h)
  have e1 : dx l m ≠ 8 := fun h => h2 ((dxc l m).2.2.2.2.mp h)
  generalize dx l m = e at *
  obtain ⟨n1, n2, n3, n4, n5, n6⟩ := e8 e x e0 e1
  obtain ⟨-, -, t⟩ := tA_ok.2 e
  obtain ⟨t1, t2⟩ := t x
  unfold oX wf wX
  rw [get_tab 0 _ x.2, if_congr c1 rfl rfl, if_congr c2 rfl rfl, if_congr c3 rfl rfl]
  simp only [cond_beq]
  by_cases a : lk tA e x = 8 ∨ lk tA e x = dx e 8
  · have b := t1.mp a
    have r : (if x.val = 8 then Y else if x.val = Nat.xor (rA e).val 8 then Y else if x.val = (rA e).val then K else 1024) = Y := by
      rcases b with b | b
      · rw [if_pos (by rw [b]; rfl)]
      · have b' : x.val = Nat.xor (rA e).val 8 := (congrArg Fin.val b).trans n6
        by_cases h : x.val = 8
        · rw [if_pos h]
        · rw [if_neg h, if_pos b']
    rw [r]
    rcases a with a | a
    · rw [if_pos a, if_neg (by rw [a]; exact n1.symm), if_neg (by rw [a]; exact e1.symm)]; simpa using hy
    · rw [if_neg (by rw [a]; exact n1), if_pos a, if_neg (by rw [a]; exact n2)]; simpa using hy
  · have b := mt t1.mpr a
    rw [if_neg fun h => a (Or.inl h), if_neg fun h => a (Or.inr h), if_neg (show ¬x.val = 8 from fun h => b (Or.inl (Fin.ext h))), if_neg (show ¬x.val = Nat.xor (rA e).val 8 from fun h => b (Or.inr (Fin.ext (h.trans n6.symm)))), one_mul, one_mul]
    by_cases c : x = rA e
    · rw [if_pos (t2.mpr c), if_pos (by rw [c])]; exact hk
    · rw [if_neg fun h => c (t2.mp h), if_neg fun h => c (Fin.ext h)]; norm_num
/-- `KPOK` for one class. -/
theorem kp_of {κ k : ℚ} {Y K : ℕ} (κ0 : 0 ≤ κ) (k0 : 0 ≤ k) (hy : κ ≤ Y / 1024) (hk : k ≤ K / 1024) {TT : Lf → List (List ℕ)} (ck : ∀ e, e ≠ 0 → e ≠ 8 → chO 8 29 28 255 1 B P64 Q40 (wX (rA e).val Y K) R11 (TT (rA e)) = true) :
    KPOK 28 κ k (fun e => t3 8 (TT (rA e))) := fun Z _ _ M l m x h1 h2 hq hx => by
  have ck := ck (dx l m) (fun h => h1 ((dxc l m).2.2.2.1.mp h)) (fun h => h2 ((dxc l m).2.2.2.2.mp h))
  rw [← card1] at ck
  have := fin1 cd1 (tg1 cd1) R11_eq (by norm_num) (by rw [pow_one]) (by norm_num) (by norm_num) Q40_pos ck M hq (fun _ => by omega) hx (sA_aut (dx l m) l) (oX l m κ k) (oX_nonneg l m κ0 k0)
    (oX_le h1 h2 hy hk) (fun r => pz M l r) fun r => by rw [sA_0]; exact pz_le M l r
  rw [sA_0] at this
  simp only [oX_prod] at this; exact this
/-- `TDOK` for all classes. -/
theorem td_of {κ : ℚ} {Y : ℕ} (κ0 : 0 ≤ κ) (hy : κ ≤ Y / 1024) {TT : Lf → List (List ℕ)} (ck : ∀ e, e ≠ 0 → e ≠ 8 → ∃ d G C, lv 0 (rA e) = d ∧ gTB N1 [6, 7, 7, 4] d = G ∧ gTC N1 [6, 7, 7, 4] d = C ∧ chT 8 29 28 255 B P64 Q40 (wX (rA e).val Y 1024) (rA e).val d G C (TT (rA e)) = true) :
    TDOK 28 κ (fun e => t4 8 (TT (rA e))) := fun Z _ _ M l m x z h1 h2 hq hx => by
  have e0 : dx l m ≠ 0 := fun h => h1 ((dxc l m).2.2.2.1.mp h)
  have e1 : dx l m ≠ 8 := fun h => h2 ((dxc l m).2.2.2.2.mp h)
  obtain ⟨d, G, C, hd, hG, hC, ck⟩ := ck (dx l m) e0 e1
  rw [← card1] at ck
  have := fin2 cd1 (e8 (dx l m) 0 e0 e1).2.2.2.1 hd hG hC (by norm_num) (by norm_num) (by norm_num) Q40_pos ck M hq (fun _ => by omega) hx (sA_aut (dx l m) l) (oX l m κ 1) (oX_nonneg l m κ0 zero_le_one)
    (oX_le h1 h2 hy (by norm_num)) (fun r => pz2 M l m r) fun r => by rw [sA_0, sA_e, (dxc l m).1]; exact pz2_le M l m r
  rw [sA_0, sA_e, (dxc l m).1] at this
  simp only [oX_prod, one_pow, mul_one] at this; exact this
end
end P512G
/-! # Second moments: final form -/
namespace P512G
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option maxRecDepth 100000
open ShrincsGolfCandidate.M167_2832.OccFirewall (umean umean_const umean_mono umean_nonneg)
open P512S
open Finset
section
attribute [local instance 10] Classical.propDecidable
variable {Z : Type} [Fintype Z] [DecidableEq Z] {V : Type} [Fintype V] [Nonempty V] {dg : V → ℕ → ℕ}
theorem c1_aut {σ : Equiv.Perm Lf} (h : Aut σ) (M : Finset Z) (l : Lf) (r : Z → Lf) : c1 dg M (σ l) (fun i => σ (r i)) = c1 dg M l r :=
  sum_congr rfl fun w _ => sum_congr rfl fun v _ => ind_iff (cov_aut h M (dg w) l r v)
theorem fin3 {cp : List ℕ} {NT : T4} (hc : CdOk dg cp NT) {A n q B P Q d : ℕ} {W : List ℕ} {T : List (List ℕ)} {D : T4} {e : Lf} (he : e ≠ 0) (hd : lv 0 e = d) (hG : DLg A PRg (grT NT cp 1) = D)
    (hA : A ≤ 30) (hn : n ≤ 30) (hq : q < 29) (hQ : 0 < Q) (ck : chS A n q (Fintype.card V) B P Q W e.val d D T = true) (M : Finset Z) (hZ : Fintype.card Z ≤ q) (hb : M.card < A → Fintype.card Z - M.card < n) {x z : ℕ} (hx : x + z ≤ Fintype.card Z)
    {σ : Equiv.Perm Lf} (hσ : Aut σ) (ω : Lf → ℚ) (ω0 : ∀ x, 0 ≤ ω x) (hω : ∀ x, ω (σ x) ≤ wf W x / 1024) (p : (Z → Lf) → ℚ) (p0 : ∀ r, 0 ≤ p r) (hp : ∀ r, p r ≤ (c1 dg M (σ 0) r : ℚ) / (Fintype.card V : ℚ) ^ (M.card + 1)) :
    umean (Z → Lf) (fun r => if hs univ {σ 0} r = x ∧ hs univ {σ e} r = z then p r ^ 2 * ∏ i, ω (r i) else 0) ≤ rd A P T M.card (Fintype.card Z - M.card) (29 * x + z) / Q := by
  have c0 : (0 : ℚ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have cn : ((Fintype.card V : ℚ) ^ (2 * M.card + 2)).num = (Fintype.card V : ℤ) ^ (2 * M.card + 2) := by rw [show (Fintype.card V : ℚ) ^ (2 * M.card + 2) = ((Fintype.card V ^ (2 * M.card + 2) : ℕ) : ℚ) by push_cast; rfl, Rat.num_natCast]; push_cast; rfl
  refine to_mean σ W ω ω0 hω (fun r => hs univ {σ 0} r = x ∧ hs univ {σ e} r = z) (fun r => p r ^ 2) (fun r => c1 dg M 0 r ^ 2) (c := (Fintype.card V : ℚ) ^ (2 * M.card + 2)) (by positivity) (fun r => by positivity) (fun r => ?_) hQ ?_ (by rw [cn]; push_cast; rfl)
  · refine (pow_le_pow_left₀ (p0 _) (hp _) 2).trans_eq ?_
    rw [c1_aut hσ, div_pow, ← pow_mul, show (M.card + 1) * 2 = 2 * M.card + 2 by ring]; push_cast; rfl
  rw [cn]
  simp only [hs_ht, ht_perm]
  exact law3 hc he hd hG hA hn hq ck M hZ hb hx
end
variable {B : ℕ} {T : List (List ℕ)}
theorem pz_nonneg {Z : Type} [Fintype Z] [DecidableEq Z] (M : Finset Z) (l : Lf) (r : Z → Lf) : 0 ≤ pz M l r := umean_nonneg fun v => frZ1_nonneg M l r v
/-- `S8OK`. -/
theorem s8_of {D : T4} (hD : DLg 8 PRg (grT N1 [6, 7, 7, 4] 1) = D) {z : ℚ} {Z' : ℕ} (z0 : 0 ≤ z) (hz : z ≤ Z' / 1024) (ck : chS 8 29 28 255 B P64 Q40 (wY 1024 Z') 8 0 D T = true) : S8OK 28 z (t4 8 T) := fun Z _ _ M l x y hq hx => by
  rw [← card1] at ck
  have := fin3 cd1 (e := 8) (by decide) (by decide) hD (by norm_num) (by norm_num) (by norm_num) Q40_pos ck M hq (fun _ => by omega) hx (sg_aut id (fun _ _ => rfl) l) (o8 l 1 z) (o8_nonneg l zero_le_one z0)
    (o8_le (by norm_num) hz) (fun r => pz M l r) (fun r => pz_nonneg M l r) fun r => by rw [s1_0]; exact pz_le M l r
  rw [s1_0, s1_8] at this
  refine Eq.trans_le ?_ this
  congr 1; funext r
  split_ifs with c
  · rw [o8_prod, c.1, c.2, one_pow, one_mul]
  · rfl
/-- `SDOK` for all classes. -/
theorem sd_of {D : T4} (hD : DLg 8 PRg (grT N1 [6, 7, 7, 4] 1) = D) {κ : ℚ} {Y : ℕ} (κ0 : 0 ≤ κ) (hy : κ ≤ Y / 1024) {TT : Lf → List (List ℕ)}
    (ck : ∀ e, e ≠ 0 → e ≠ 8 → ∃ d, lv 0 (rA e) = d ∧ chS 8 29 28 255 B P64 Q40 (wX (rA e).val Y 1024) (rA e).val d D (TT (rA e)) = true) :
    SDOK 28 κ (fun e => t4 8 (TT (rA e))) := fun Z _ _ M l m x z h1 h2 hq hx => by
  have e0 : dx l m ≠ 0 := fun h => h1 ((dxc l m).2.2.2.1.mp h)
  have e1 : dx l m ≠ 8 := fun h => h2 ((dxc l m).2.2.2.2.mp h)
  obtain ⟨d, hd, ck⟩ := ck (dx l m) e0 e1
  rw [← card1] at ck
  have := fin3 cd1 (e8 (dx l m) 0 e0 e1).2.2.2.1 hd hD (by norm_num) (by norm_num) (by norm_num) Q40_pos ck M hq (fun _ => by omega) hx (sA_aut (dx l m) l) (oX l m κ 1) (oX_nonneg l m κ0 zero_le_one)
    (oX_le h1 h2 hy (by norm_num)) (fun r => pz M l r) (fun r => pz_nonneg M l r) fun r => by rw [sA_0]; exact pz_le M l r
  rw [sA_0, sA_e, (dxc l m).1] at this
  simp only [oX_prod, one_pow, mul_one] at this; exact this
end P512G
/-! # Two owners: final form -/
namespace P512G
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option maxRecDepth 100000
open ShrincsGolfCandidate.M167_2832.OccFirewall (umean umean_const umean_mono umean_nonneg)
open P512S
open Finset
/-- Exact entries for few signatures of both owners; else one owner counts as covered. -/
def jT (A n : ℕ) (T : List (List (List ℕ))) (Tb : List (List ℕ)) : Tb4 := fun a a' c x =>
  if a < A ∧ a' < A ∧ c < n then ((get 0 (get [] (get [] T (max a a')) (min a a')) c / P64 ^ x % P64 : ℕ) : ℚ) / Q40 else if a ≤ a' then t3 A Tb a (a' + c) x else t3 A Tb a' (a + c) x
section
attribute [local instance 10] Classical.propDecidable
variable {Z : Type} [Fintype Z] [DecidableEq Z] {V : Type} [Fintype V] [Nonempty V] {dg : V → ℕ → ℕ}
theorem finJ {cp : List ℕ} {NT : T4} (hc : CdOk dg cp NT) {A n q : ℕ} {W : List ℕ} {T G : List (List (List ℕ))} {Tb : List (List ℕ)} (hG : grT NT cp 1 = G) (hA : 2 ≤ A) (hq : q < 29)
    (LJ : ∀ {M M' : Finset Z}, Disjoint M M' → M.card < A → M'.card ≤ M.card → Fintype.card Z - M.card - M'.card < n → ∀ {x : ℕ}, x ≤ Fintype.card Z → (∑ r : Z → Lf, if ht 0 r = x then c1 dg M 0 r * c1 dg M' 0 r * ∏ i, (wf W (r i) : ℤ) else 0) * Q40 ≤
      ((get 0 (get [] (get [] T M.card) M'.card) (Fintype.card Z - M.card - M'.card) / P64 ^ x % P64 : ℕ) : ℤ) * ((Fintype.card V : ℤ) ^ (M.card + M'.card + 2) * 16384 ^ Fintype.card Z)) {B' : ℕ} (cb : chO A 29 q (Fintype.card V) 1 B' P64 Q40 W G Tb = true) {M M' : Finset Z} (dj : Disjoint M M') (hZ : Fintype.card Z ≤ q) {x : ℕ} (hx : x ≤ Fintype.card Z)
    {σ : Equiv.Perm Lf} (hσ : Aut σ) (ω : Lf → ℚ) (ω0 : ∀ x, 0 ≤ ω x) (hω : ∀ x, ω (σ x) ≤ wf W x / 1024) (p : Finset Z → (Z → Lf) → ℚ) (p0 : ∀ M r, 0 ≤ p M r) (hp : ∀ M r, p M r ≤ (c1 dg M (σ 0) r : ℚ) / (Fintype.card V : ℚ) ^ (M.card + 1)) :
    umean (Z → Lf) (fun r => if hs univ {σ 0} r = x then p M r * p M' r * ∏ i, ω (r i) else 0) ≤ jT A n T Tb M.card M'.card (Fintype.card Z - M.card - M'.card) x := by
  have c0 : (0 : ℚ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have pw : ∀ r : Z → Lf, 0 ≤ ∏ i : Z, ω (r i) := fun r => prod_nonneg fun i _ => ω0 _
  have Ms : M.card + M'.card ≤ Fintype.card Z := by rw [← card_union_of_disjoint dj]; exact card_le_univ _
  have p1 : ∀ M r, p M r ≤ 1 := fun M r => (hp M r).trans (by
    rw [div_le_one (by positivity)]; have := c1_le (dg := dg) M (σ 0) r; exact_mod_cast this)
  have ex : ∀ {M M' : Finset Z}, Disjoint M M' → M.card < A → M'.card ≤ M.card → Fintype.card Z - M.card - M'.card < n →
      umean (Z → Lf) (fun r => if hs univ {σ 0} r = x then p M r * p M' r * ∏ i, ω (r i) else 0) ≤ ((get 0 (get [] (get [] T M.card) M'.card) (Fintype.card Z - M.card - M'.card) / P64 ^ x % P64 : ℕ) : ℚ) / Q40 := fun {M M'} dj ha ha' hn => by
    have cn : ((Fintype.card V : ℚ) ^ (M.card + M'.card + 2)).num = (Fintype.card V : ℤ) ^ (M.card + M'.card + 2) := by rw [show (Fintype.card V : ℚ) ^ (M.card + M'.card + 2) = ((Fintype.card V ^ (M.card + M'.card + 2) : ℕ) : ℚ) by push_cast; rfl, Rat.num_natCast]; push_cast; rfl
    refine to_mean σ W ω ω0 hω (fun r => hs univ {σ 0} r = x) (fun r => p M r * p M' r) (fun r => c1 dg M 0 r * c1 dg M' 0 r) (c := (Fintype.card V : ℚ) ^ (M.card + M'.card + 2)) (by positivity) (fun r => mul_nonneg (c1_nonneg M 0 r) (c1_nonneg M' 0 r)) (fun r => ?_) Q40_pos ?_ (by rw [cn]; push_cast; rfl)
    · refine (mul_le_mul (hp M _) (hp M' _) (p0 _ _) ((p0 _ _).trans (hp M _))).trans_eq ?_
      rw [c1_aut hσ, c1_aut hσ, div_mul_div_comm, ← pow_add, show M.card + 1 + (M'.card + 1) = M.card + M'.card + 2 by ring]; push_cast; rfl
    rw [cn]
    simp only [hs_ht, ht_perm]
    exact LJ dj ha ha' hn hx
  have on : ∀ M M' : Finset Z, umean (Z → Lf) (fun r => if hs univ {σ 0} r = x then p M r * p M' r * ∏ i, ω (r i) else 0) ≤ t3 A Tb M.card (Fintype.card Z - M.card) x := fun M M' => by
    refine (umean_mono fun r => ?_).trans (fin1 hc (tg1 hc) hG (by norm_num) (by rw [pow_one]) hA (by norm_num) Q40_pos cb M hZ (fun _ => by omega) hx hσ ω ω0 hω (p M) fun r => hp M r)
    split_ifs
    · exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (p0 M r) (p1 M' r)) (pw r)
    · exact le_rfl
  have sw : (fun r : Z → Lf => if hs univ {σ 0} r = x then p M r * p M' r * ∏ i, ω (r i) else 0) = fun r => if hs univ {σ 0} r = x then p M' r * p M r * ∏ i, ω (r i) else 0 := funext fun r => by rw [mul_comm (p M r)]
  unfold jT
  split_ifs with h1 h2
  · rcases le_total M'.card M.card with h | h
    · rw [max_eq_left h, min_eq_right h]; exact ex dj h1.1 h h1.2.2
    · rw [max_eq_right h, min_eq_left h, sw, Nat.sub_right_comm]; exact ex dj.symm h1.2.1 h (by omega)
  · have := on M M'; rwa [show Fintype.card Z - M.card = M'.card + (Fintype.card Z - M.card - M'.card) by omega] at this
  · rw [sw]; have := on M' M; rwa [show Fintype.card Z - M'.card = M.card + (Fintype.card Z - M.card - M'.card) by omega] at this
end
variable {B B' : ℕ} {T PI : List (List (List ℕ))} {Tb : List (List ℕ)}
/-- `J1OK`. -/
theorem j1_of (hR : PIg = PI) {κ : ℚ} {K : ℕ} (k0 : 0 ≤ κ) (hκ : κ ≤ K / 1024) (ck : ∀ a < 8, ∃ As, a ∈ As ∧ chJ As 8 29 28 255 B P64 Q40 (wY K 1024) PI R11 T = true) (cb : chO 8 29 28 255 1 B' P64 Q40 (wY K 1024) R11 Tb = true) :
    J1OK 28 κ (jT 8 29 T Tb) := fun Z _ _ M M' l x dj hq hx => by
  rw [← card1] at ck cb
  have := finJ cd1 (n := 29) R11_eq (by norm_num) (by norm_num) (fun {M M'} dj ha ha' hn x hx => by obtain ⟨As, hm, ck⟩ := ck M.card ha; exact lawJ cd1 hR R11_eq ck dj hq hm ha ha' hn hx) cb dj hq hx (sg_aut id (fun _ _ => rfl) l) (o8 l κ 1) (o8_nonneg l k0 zero_le_one) (o8_le hκ (by norm_num)) (fun M r => pz M l r) (fun M r => pz_nonneg M l r) fun M r => by rw [s1_0]; exact pz_le M l r
  rw [s1_0] at this
  simp only [o8_prod, one_pow, mul_one] at this; exact this
/-- `TGOK`. -/
theorem tg_of (hR : PIg = PI) (e : Lf) {k t v : ℕ} {ke τ ν : ℚ} (k0 : 0 ≤ ke) (t0 : 0 ≤ τ) (v0 : 0 ≤ ν) (hk : ke ≤ k / 1024) (ht : τ ≤ t / 1024) (hv : ν ≤ v / 1024)
    {XX : List T4} (hX : ∀ U < 16, exJ 8 B PI R01 (wL (rZ e).val k t v) U = get [] XX U) (hl : XX.length = 16) (ck : chX 8 1 28 255 B P64 Q40 (wL (rZ e).val k t v) XX T = true) (cb : chO 8 29 28 255 1 B' P64 Q40 (wL (rZ e).val k t v) R01 Tb = true) :
    TGOK 28 (P512S.wt e ke τ ν) (jT 8 1 T Tb) := fun Z _ _ M M' l x dj hq hx => by
  rw [← card0] at ck cb
  have := finJ cd0 (n := 1) R01_eq (by norm_num) (by norm_num) (fun {M M'} dj ha ha' hn x hx => lawX cd0 hR R01_eq hX hl ck dj hq ha ha' hn hx) cb dj hq hx (sZ_aut e l) (fun x => P512S.wt e ke τ ν (dx l x)) (fun x => wt_nonneg e k0 t0 v0 _) (wt_sZ hk ht hv) (fun M r => pz0 M l r) (fun M r => umean_nonneg fun v => fr0_nonneg M l r v) fun M r => by rw [sZ_0]; exact pz0_le M l r
  rw [sZ_0] at this; exact this
end P512G
