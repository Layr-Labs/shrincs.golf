import ShrincsGolfCandidate.S2795.PathLawN
/-! # The rounded local laws of rounds 0 and 1 (`PathLawK.lean`)

`fL` is one slot of the program's table before rounding; `lawF`: it bounds the exact law, also for owner load 8 and above (counted as covered). -/
set_option exponentiation.threshold 100000
set_option maxRecDepth 100000
namespace P512E
set_option linter.unusedSectionVars false
open Finset
open ShrincsGolfCandidate.M167_2832.SplitFast (force force_eq force1 force1_eq force2 force2_eq nth mp mp_eq nth_map cond_ble)
open ShrincsGolfCandidate.M167_2832.SplitPack (pack pack_congr pack_append pack_mod pack_div pack_ceil pack_mul pack_lt pack_add)
open ShrincsGolfCandidate.M167_2832.OccFirewall (umean umean_const umean_mono umean_congr umean_mul_right umean_nonneg)
open P512 (dt tk ones)
open P512S (rl rl_congr at3 cdv le_cdv slot slot_pack pack_slot sc8 sum_cdv)

/-! ### Rounding and cutting -/
theorem cdv_lt {W sh v : ℕ} (h : v + (2 ^ sh - 1) < 2 ^ W) : cdv v sh < 2 ^ W := lt_of_le_of_lt (Nat.div_le_self _ _) h
theorem cdv0 (sh : ℕ) : cdv 0 sh = 0 := by unfold cdv; rw [zero_add]; exact Nat.div_eq_of_lt (Nat.sub_lt (by positivity) one_pos)
theorem spl_eq {W q n sh : ℕ} (hW : 0 < W) (hs : sh ≤ W) (hn : n ≤ q + 1) {f : ℕ → ℕ} (hf : ∀ j < 16 * n, f j + (2 ^ sh - 1) < 2 ^ W) :
    spl (W * 16) (2 ^ (W * 16) - 1) (ones W (16 * (q + 1)) * (2 ^ sh - 1)) sh (ones W (16 * (q + 1)) * (2 ^ (W - sh) - 1)) n (pack W (16 * n) f) = rl n fun e => pkD W 16 fun d => cdv (f (16 * e + (15 - d))) sh := by
  obtain ⟨r, hr⟩ : ∃ r, q + 1 = n + r := ⟨q + 1 - n, by omega⟩
  set f' : ℕ → ℕ := fun j => if j < 16 * n then f j else 0 with hf'
  have p1 : pack W (16 * n) f = pack W (16 * (q + 1)) f' := by
    rw [hr, mul_add, pack_append, pack_congr (g := f') fun j hj => (if_pos hj).symm]
    have : (pack W (16 * r) fun i => f' (16 * n + i)) = 0 := sum_eq_zero fun i _ => by simp [hf']
    rw [this, mul_zero, add_zero]
  have hf2 : ∀ j < 16 * (q + 1), f' j + (2 ^ sh - 1) < 2 ^ W := fun j _ => by
    by_cases h : j < 16 * n
    · simp only [hf', h, if_true]; exact hf j h
    · simp only [hf', h, if_false, zero_add]
      exact lt_of_lt_of_le (Nat.sub_lt (by positivity) one_pos) (Nat.pow_le_pow_right (by norm_num) hs)
  have p2 : Nat.land (Nat.shiftRight (Nat.add (pack W (16 * n) f) (ones W (16 * (q + 1)) * (2 ^ sh - 1))) sh) (ones W (16 * (q + 1)) * (2 ^ (W - sh) - 1)) = pack W (16 * (q + 1)) fun i => cdv (f' i) sh := by
    rw [p1, ones_mul hW, ones_mul hW]
    refine Eq.trans ?_ (pack_ceil hs _ hf2)
    rw [← Nat.shiftRight_eq_div_pow]; rfl
  unfold spl
  rw [force_eq, p2, tb_rl]
  refine rl_congr rfl fun e he => ?_
  obtain ⟨k, hk⟩ : ∃ k, 16 * (q + 1) = 16 * e + (16 + k) := ⟨16 * (q + 1) - 16 * e - 16, by omega⟩
  have lt : ∀ i < 16 * (q + 1), cdv (f' i) sh < 2 ^ W := fun i hi => cdv_lt (hf2 i hi)
  refine (Nat.and_two_pow_sub_one_eq_mod _ _).trans ?_
  have : Nat.shiftRight (pack W (16 * (q + 1)) fun i => cdv (f' i) sh) (Nat.mul (W * 16) e) = pack W (16 + k) fun i => cdv (f' (16 * e + i)) sh := by
    refine (Nat.shiftRight_eq_div_pow _ _).trans ?_
    rw [show Nat.mul (W * 16) e = W * (16 * e) from by simp only [Nat.mul_eq]; ring, pow_mul, hk, pack_div (a := 16 * e) (16 + k) fun i hi => lt i (by omega)]
  rw [this, pow_mul, pack_mod k fun i hi => lt (16 * e + i) (by omega)]
  unfold pkD
  refine pack_congr fun j hj => ?_
  simp only [hf']
  rw [if_pos (by omega)]
  congr 2; omega

/-! ### One row -/
/-- Slots of a row number, rounded: score `d`, hits `e` in `Ex`. -/
def wL (W sh : ℕ) (L : ℕ → ℕ) (x e d : ℕ) : ℕ := if d ≤ 15 then cdv (slot W (L x) (16 * e + (15 - d))) sh else 0
/-- Total of a row. -/
def rowT (s : ℕ) (F : ℕ → ℕ → ℕ) : ℕ := ∑ x ∈ range (s + 1), ∑ j ∈ range (16 * (s - x + 1)), F x j
theorem le_rowT {s : ℕ} (F : ℕ → ℕ → ℕ) {x j : ℕ} (hx : x ≤ s) (hj : j < 16 * (s - x + 1)) : F x j ≤ rowT s F :=
  (single_le_sum (f := F x) (fun _ _ => Nat.zero_le _) (mem_range.mpr hj)).trans (single_le_sum (f := fun x => ∑ j ∈ range (16 * (s - x + 1)), F x j) (fun _ _ => Nat.zero_le _) (mem_range.mpr (Nat.lt_succ_of_le hx)))

theorem row_ok {W q s sh : ℕ} (hW : 0 < W) (hs : s ≤ q) (hq : q ≤ 28) (h : 4 * q + 33 + sh < W) {L : ℕ → ℕ} {F : ℕ → ℕ → ℕ} (hL : ∀ x ≤ s, L x = pack W (16 * (s - x + 1)) (F x))
    (hT : rowT s F ≤ 16 ^ s * (2 ^ sh * (2 ^ 32 + 2 ^ 30))) :
    (∀ x ≤ s, ∀ j < 16 * (s - x + 1), slot W (L x) j = F x j) ∧
    (∀ x ≤ s, spl (W * 16) (2 ^ (W * 16) - 1) (ones W (16 * (q + 1)) * (2 ^ sh - 1)) sh (ones W (16 * (q + 1)) * (2 ^ (W - sh) - 1)) (s - x + 1) (L x) = rl (s - x + 1) fun e => pkD W 16 (wL W sh L x e)) ∧
    ∑ x ∈ range (s + 1), ∑ e ∈ range (s - x + 1), ∑ d ∈ range 16, wL W sh L x e d ≤ 16 ^ s * 2 ^ 33 := by
  have e16 : (16 : ℕ) ^ s = 2 ^ (4 * s) := by rw [pow_mul]; norm_num
  have bd : rowT s F + 2 ^ sh ≤ 2 ^ (4 * q + 33 + sh) := by
    refine (Nat.add_le_add_right hT _).trans ?_
    have h1 : (16 : ℕ) ^ s ≤ 2 ^ (4 * q) := e16 ▸ Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 := Nat.mul_le_mul_right (2 ^ sh * (2 ^ 32 + 2 ^ 30)) h1
    have h3 : 2 ^ sh ≤ 2 ^ (4 * q) * 2 ^ sh := Nat.le_mul_of_pos_left _ (by positivity)
    refine (Nat.add_le_add h2 h3).trans ?_
    rw [pow_add, pow_add]
    calc _ = 2 ^ (4 * q) * 2 ^ sh * (2 ^ 32 + 2 ^ 30 + 1) := by ring
      _ ≤ 2 ^ (4 * q) * 2 ^ sh * 2 ^ 33 := Nat.mul_le_mul_left _ (by norm_num)
      _ = _ := by ring
  have bW : 2 ^ (4 * q + 33 + sh) < 2 ^ W := Nat.pow_lt_pow_right (by norm_num) h
  have p0 : 0 < 2 ^ sh := by positivity
  have lt : ∀ x ≤ s, ∀ j < 16 * (s - x + 1), F x j + (2 ^ sh - 1) < 2 ^ W := fun x hx j hj => by have := le_rowT F hx hj; omega
  have sl : ∀ x ≤ s, ∀ j < 16 * (s - x + 1), slot W (L x) j = F x j := fun x hx j hj => by
    rw [hL x hx]; exact slot_pack (fun i hi => by have := lt x hx i hi; omega) hj
  refine ⟨sl, fun x hx => ?_, ?_⟩
  · rw [hL x hx, spl_eq hW (by omega) (by omega) (lt x hx)]
    refine rl_congr rfl fun e he => pkD_congr fun d hd => ?_
    unfold wL
    rw [if_pos (by omega), sl x hx _ (by omega)]
  · have h1 : ∀ x ∈ range (s + 1), ∑ e ∈ range (s - x + 1), ∑ d ∈ range 16, wL W sh L x e d = ∑ j ∈ range (16 * (s - x + 1)), cdv (F x j) sh := fun x hx => by
      rw [mul_comm 16, sum_rmul]
      refine sum_congr rfl fun e he => ?_
      rw [← sum_range_reflect]
      refine sum_congr rfl fun d hd => ?_
      rw [mem_range] at hx he hd
      unfold wL
      rw [if_pos (by omega), sl x (by omega) _ (by omega)]
      congr 2; omega
    rw [sum_congr rfl h1]
    have h2 : (∑ x ∈ range (s + 1), ∑ j ∈ range (16 * (s - x + 1)), cdv (F x j) sh) * 2 ^ sh ≤ rowT s F + (∑ x ∈ range (s + 1), 16 * (s - x + 1)) * 2 ^ sh := by
      unfold rowT
      rw [sum_mul, sum_mul, ← sum_add_distrib]
      exact sum_le_sum fun x _ => sum_cdv _ _ _
    have h3 : ∑ x ∈ range (s + 1), 16 * (s - x + 1) ≤ 2 ^ 30 := by
      refine (sum_le_sum fun x _ => show 16 * (s - x + 1) ≤ 16 * 29 by omega).trans ?_
      rw [sum_const, card_range, smul_eq_mul]; omega
    refine Nat.le_of_mul_le_mul_right ((h2.trans (Nat.add_le_add hT (Nat.mul_le_mul_right _ h3))).trans ?_) p0
    have h4 : 1 ≤ 16 ^ s := Nat.one_le_pow _ _ (by norm_num)
    calc _ = 2 ^ sh * (16 ^ s * (2 ^ 32 + 2 ^ 30) + 1 * 2 ^ 30) := by ring
      _ ≤ 2 ^ sh * (16 ^ s * (2 ^ 32 + 2 ^ 30) + 16 ^ s * 2 ^ 30) := Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_right _ h4) _)
      _ ≤ 2 ^ sh * (16 ^ s * 2 ^ 33) := Nat.mul_le_mul_left _ (by rw [← mul_add]; exact Nat.mul_le_mul_left _ (by norm_num))
      _ = _ := by ring

/-! ### The exact law below the numbers -/
section
attribute [local instance 10] Classical.propDecidable
variable {Om : Type} [Fintype Om] (dg : Om → Fin 4 → ℕ)
/-- Local rule: moment `m` of the covered share and its score; owner load 8 or more counts as covered. -/
noncomputable def fa8 {Z : Type} (m : ℕ) (M : Finset Z) (l : L16) (r : Z → L16) (v : M → Om) : ℚ := if 8 ≤ M.card then 1 else fr4 dg M l r v ^ m
/-- **Exact law** by hits and score. -/
noncomputable def lwU (m : ℕ) (sc : ℚ → ℕ) (mo : ℕ) {Z : Type} [Fintype Z] [DecidableEq Z] (M : Finset Z) (l : L16) (x e d : ℕ) : ℚ :=
  umean (Z → L16) fun r => umean (M → Om) fun v => if hs univ {l} r = x ∧ hs univ (Ex mo l) r = e ∧ sc8 sc M.card (fr4 dg M l r v) = d then fa8 dg m M l r v else 0

/-- What the number table `nm` satisfies (`nm_cnt`, `nm_cn8`). -/
structure NmOK (cp : Fin 4 → ℕ) (N m mo W q : ℕ) (nm : ℕ → ℕ → ℕ → ℕ) : Prop where
  cap : ∀ w j, dg w j ≤ cp j
  card : Fintype.card Om = N
  zero : ∀ s, nm s 0 0 = 0
  cnt : ∀ {Z : Type} [Fintype Z] [DecidableEq Z] (M : Finset Z) (l : L16) {s a x : ℕ}, Fintype.card Z = s → s ≤ q → M.card = a → a < 8 → x ≤ s → a + x ≠ 0 → nm s a x = pack W (16 * (s - x + 1)) (cnt dg cp m (sN N) mo M l x)
  cn8 : ∀ {Z : Type} [Fintype Z] [DecidableEq Z] (l : L16) {s x : ℕ}, Fintype.card Z = s → x ≤ s → nm s 8 x = pack W (16 * (s - x + 1)) (cn8 mo (Z := Z) l x)

variable {dg} {cp : Fin 4 → ℕ} {N m mo W q : ℕ} {nm : ℕ → ℕ → ℕ → ℕ}
/-- Slot `j` of the scaled number: own load `a`, 8 for 8 and more. -/
def fL (W Pw N m : ℕ) (nm : ℕ → ℕ → ℕ → ℕ) (s a x j : ℕ) : ℕ := slot W (nm s a x) j * fcE Pw N m a

theorem Rk_le (Pw : ℕ) {N k : ℕ} (hN : 0 < N) : Rk Pw N k * N ^ k ≤ 2 ^ Pw + N ^ k := by
  have : 0 < N ^ k := by positivity
  unfold Rk; refine (Nat.div_mul_le_self _ _).trans (by omega)
theorem le_Rk (Pw : ℕ) {N k : ℕ} (hN : 0 < N) : 2 ^ Pw ≤ Rk Pw N k * N ^ k := by
  have h : 0 < N ^ k := by positivity
  unfold Rk
  have := Nat.lt_div_mul_add (a := 2 ^ Pw + (N ^ k - 1)) h
  omega

theorem cn8_mass {Z : Type} [Fintype Z] [DecidableEq Z] (mo : ℕ) (l : L16) : rowT (Fintype.card Z) (cn8 mo (Z := Z) l) ≤ 16 ^ Fintype.card Z := by
  unfold rowT cn8
  have h1 : ∀ x ∈ range (Fintype.card Z + 1), ∑ j ∈ range (16 * (Fintype.card Z - x + 1)), (∑ r ∈ (univ : Finset (Z → L16)).filter fun r => hs univ {l} r = x, if 16 * hs univ (Ex mo l) r + 15 = j then 1 else 0) ≤
      ∑ r : Z → L16, if hs univ {l} r = x then 1 else 0 := fun x _ => by
    rw [sum_comm, sum_filter]
    refine sum_le_sum fun r _ => ?_
    rw [sum_ite_eq (range _)]
    split_ifs <;> norm_num
  refine (sum_le_sum h1).trans ?_
  rw [sum_comm]
  refine (sum_le_sum fun r _ => show _ ≤ 1 by rw [sum_ite_eq (range _)]; split_ifs <;> norm_num).trans (le_of_eq ?_)
  simp

/-- **The scaled numbers**: they pack their slots, their total is small, and they bound the exact law. -/
theorem lawF (H : NmOK dg cp N m mo W q nm) [Nonempty Om] (hm : 1 ≤ m) {sc : ℚ → ℕ} (hsc : ∀ T, 1 ≤ T → T ≤ N → sc ((T : ℚ) / N) = sN N T) {Pw : ℕ} (hP : N ^ (m + 7) ≤ 2 ^ (Pw - 2)) (hW : 16 ^ q * N ^ (m + 7) < 2 ^ W) {s : ℕ} (hsq : s ≤ q) :
    (∀ a ≤ 8, a ≤ s → (∀ x ≤ s, nm s a x * fcE Pw N m a = pack W (16 * (s - x + 1)) (fL W Pw N m nm s a x)) ∧ rowT s (fL W Pw N m nm s a) ≤ 16 ^ s * (2 ^ Pw + 2 ^ (Pw - 2))) ∧
    ∀ {Z : Type} [Fintype Z] [DecidableEq Z] (M : Finset Z) (l : L16), Fintype.card Z = s → ∀ x e d, x + e ≤ s → d ≤ 15 → lwU dg m sc mo M l x e d * (16 ^ s * 2 ^ Pw) ≤ fL W Pw N m nm s (min M.card 8) x (16 * e + (15 - d)) := by
  have hN : 0 < N := H.card ▸ Fintype.card_pos
  have sW : 16 ^ s * N ^ (m + 7) < 2 ^ W := lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hsq)) hW
  have pk : ∀ a, a < 8 → N ^ (m + a) ≤ N ^ (m + 7) := fun a ha => Nat.pow_le_pow_right hN (by omega)
  -- slots are counts
  have A : ∀ {Z : Type} [Fintype Z] [DecidableEq Z] (M : Finset Z) (l : L16), Fintype.card Z = s → M.card < 8 → ∀ x ≤ s, M.card + x ≠ 0 → ∀ j < 16 * (s - x + 1), slot W (nm s M.card x) j = cnt dg cp m (sN N) mo M l x j := fun {Z} _ _ M l hZ ha x hx h0 j hj => by
    rw [H.cnt M l hZ hsq rfl ha hx h0]
    refine slot_pack (fun i hi => ?_) hj
    have c := cnt_mass (dg := dg) (cp := cp) m (sN N) mo M l
    rw [hZ, H.card] at c
    exact lt_of_le_of_lt ((le_rowT (s := s) (cnt dg cp m (sN N) mo M l) hx hi).trans (c.trans (Nat.mul_le_mul_left _ (pk _ ha)))) sW
  have A8 : ∀ {Z : Type} [Fintype Z] [DecidableEq Z] (l : L16), Fintype.card Z = s → ∀ x ≤ s, ∀ j < 16 * (s - x + 1), slot W (nm s 8 x) j = cn8 mo (Z := Z) l x j := fun {Z} _ _ l hZ x hx j hj => by
    rw [H.cn8 (Z := Z) l hZ hx]
    refine slot_pack (fun i hi => ?_) hj
    have c := cn8_mass (Z := Z) mo l
    rw [hZ] at c
    exact lt_of_le_of_lt ((le_rowT (s := s) (cn8 mo (Z := Z) l) hx hi).trans c) (lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (by positivity)) sW)
  refine ⟨fun a ha has => ?_, fun {Z} _ _ M l hZ x e d hx hd => ?_⟩
  · obtain ⟨M, -, hM⟩ := Finset.exists_subset_card_eq (s := (univ : Finset (Fin s))) (n := a) (by simpa using has)
    have hZ : Fintype.card (Fin s) = s := Fintype.card_fin s
    rcases Nat.lt_or_ge a 8 with h8 | h8
    · constructor
      · intro x hx
        have e1 : nm s a x = pack W (16 * (s - x + 1)) (slot W (nm s a x)) := by
          by_cases h0 : a + x = 0
          · obtain ⟨rfl, rfl⟩ : a = 0 ∧ x = 0 := by omega
            rw [H.zero]; exact (sum_eq_zero fun j _ => by simp [slot]).symm
          · rw [H.cnt M 0 hZ hsq hM h8 hx h0]
            refine pack_congr fun j hj => ?_
            rw [← H.cnt M 0 hZ hsq hM h8 hx h0, ← hM, A M 0 hZ (hM ▸ h8) x hx (hM ▸ h0) j hj]
        unfold fL; rw [← pack_mul, ← e1]
      · have c := cnt_mass (dg := dg) (cp := cp) m (sN N) mo M 0
        rw [hZ, H.card, hM] at c
        have e1 : rowT s (fL W Pw N m nm s a) ≤ rowT s (cnt dg cp m (sN N) mo M 0) * fcE Pw N m a := by
          unfold rowT; simp only [sum_mul]
          refine sum_le_sum fun x hx => sum_le_sum fun j hj => Nat.mul_le_mul_right _ ?_
          rw [mem_range] at hx hj
          by_cases h0 : a + x = 0
          · obtain ⟨rfl, rfl⟩ : a = 0 ∧ x = 0 := by omega
            rw [H.zero]; simp [slot]
          · rw [← hM, A M 0 hZ (hM ▸ h8) x (by omega) (hM ▸ h0) j hj]
        refine e1.trans ((Nat.mul_le_mul_right _ c).trans ?_)
        unfold fcE
        rw [if_pos h8, mul_assoc, mul_comm (N ^ (m + a))]
        exact Nat.mul_le_mul_left _ ((Rk_le Pw hN).trans (Nat.add_le_add_left ((pk a h8).trans hP) _))
    · obtain rfl : a = 8 := by omega
      constructor
      · intro x hx
        unfold fL; rw [← pack_mul]
        congr 1
        rw [H.cn8 (Z := Fin s) 0 hZ hx]
        exact pack_congr fun j hj => by rw [← H.cn8 (Z := Fin s) 0 hZ hx, A8 (Z := Fin s) 0 hZ x hx j hj]
      · have c := cn8_mass (Z := Fin s) mo 0
        rw [hZ] at c
        have e1 : rowT s (fL W Pw N m nm s 8) ≤ rowT s (cn8 mo (Z := Fin s) 0) * 2 ^ Pw := by
          unfold rowT; simp only [sum_mul]
          refine sum_le_sum fun x hx => sum_le_sum fun j hj => Nat.mul_le_mul (le_of_eq ?_) (le_of_eq (if_neg (by omega)))
          rw [mem_range] at hx hj
          exact A8 (Z := Fin s) 0 hZ x (by omega) j hj
        exact e1.trans ((Nat.mul_le_mul_right _ c).trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)))
  · rcases Nat.lt_or_ge M.card 8 with h8 | h8
    · rw [min_eq_left h8.le]
      have e1 : lwU dg m sc mo M l x e d = umean (Z → L16) (fun r => umean (M → Om) fun v => if hs univ {l} r = x ∧ hs univ (Ex mo l) r = e ∧ sc (fr4 dg M l r v) = d then fr4 dg M l r v ^ m else 0) := by
        unfold lwU fa8 sc8; simp only [if_neg (Nat.not_le.mpr h8)]
      have L := law_cnt (cp := cp) H.cap hm (g := sN N) (by rw [H.card]; exact hsc) mo M l x e d hd
      rw [H.card, hZ, ← e1] at L
      have R : (2 : ℚ) ^ Pw ≤ Rk Pw N (m + M.card) * N ^ (m + M.card) := by exact_mod_cast le_Rk Pw hN
      have U0 : 0 ≤ lwU dg m sc mo M l x e d := umean_nonneg fun r => umean_nonneg fun v => by
        split_ifs
        · unfold fa8; split_ifs; exacts [zero_le_one, pow_nonneg (umean_nonneg fun _ => by split_ifs <;> norm_num) m]
        · exact le_rfl
      have K : lwU dg m sc mo M l x e d * (16 ^ s * 2 ^ Pw) ≤ (if M.card + x = 0 then 0 else (cnt dg cp m (sN N) mo M l x (16 * e + (15 - d)) : ℚ)) * Rk Pw N (m + M.card) := by
        refine le_trans ?_ (mul_le_mul_of_nonneg_right L (Nat.cast_nonneg _))
        calc lwU dg m sc mo M l x e d * (16 ^ s * 2 ^ Pw) ≤ lwU dg m sc mo M l x e d * (16 ^ s * (Rk Pw N (m + M.card) * N ^ (m + M.card))) := by gcongr
          _ = _ := by ring
      refine K.trans ?_
      unfold fL fcE
      rw [if_pos h8]
      push_cast
      refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
      split_ifs with h0
      · exact Nat.cast_nonneg _
      · rw [A M l hZ h8 x (by omega) h0 _ (by omega)]
    · rw [min_eq_right h8]
      have e1 : lwU dg m sc mo M l x e d * 16 ^ s = ∑ r ∈ (univ : Finset (Z → L16)).filter fun r => hs univ {l} r = x, if hs univ (Ex mo l) r = e ∧ 0 = d then (1 : ℚ) else 0 := by
        unfold lwU fa8 sc8
        simp only [if_pos h8, umean_const]
        unfold umean
        rw [Fintype.card_fun, Fintype.card_fin, hZ]
        push_cast
        rw [div_mul_cancel₀ _ (by positivity), sum_filter]
        refine sum_congr rfl fun r _ => ?_
        by_cases h1 : hs univ {l} r = x <;> simp [h1]
      rw [← mul_assoc, e1]
      unfold fL fcE
      rw [if_neg (by omega), A8 (Z := Z) l hZ x (by omega) _ (by omega)]
      unfold cn8
      push_cast
      refine mul_le_mul_of_nonneg_right (sum_le_sum fun r _ => ?_) (by positivity)
      split_ifs with h1 h2 <;> first | exact le_rfl | exact zero_le_one | exact absurd (by rw [h1.1, ← h1.2]) h2
end
end P512E
