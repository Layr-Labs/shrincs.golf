import ShrincsGolfCandidate.S2795.PathLawK
import ShrincsGolfCandidate.S2795.PathOC
/-! # The local tables of rounds 0 and 1 (`PathKin.lean`)

`kin1_ok`, `kin0_ok`: shape, total and law of the program's tables. Round 0 has row 0 for one first owner per group and row 1 for two. -/
set_option exponentiation.threshold 100000
set_option maxRecDepth 100000
namespace P512E
set_option linter.unusedSectionVars false
open Finset
open ShrincsGolfCandidate.M167_2832.SplitFast (force force_eq force1 force1_eq force2 force2_eq nth mp mp_eq nth_map cond_ble)
open ShrincsGolfCandidate.M167_2832.SplitPack (pack pack_congr pack_mul)
open ShrincsGolfCandidate.M167_2832.OccFirewall (umean umean_const umean_mono umean_congr umean_mul_right umean_nonneg umean_sum)
open P512 (dt tk ones)
open P512S (rl rl_congr at3 cdv le_cdv slot slot_pack pack_slot sc8 sum_cdv)

/-- Shape, total and range of a local table `w s c x e d` (row `c`, hits `x`, hits `e` in `Ex`, score `d`). -/
structure KOK (W q : ℕ) (m : ℕ → ℕ) (K : List (List (List (List ℕ)))) (w : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ) : Prop where
  sh : KSh q m K fun s c x e => pkD W 16 (w s c x e)
  mass : ∀ s ≤ q, ∀ c < m s, ∑ x ∈ range (s + 1), ∑ e ∈ range (s - x + 1), ∑ d ∈ range 16, w s c x e d ≤ 16 ^ s * 2 ^ 33
  top : ∀ s c x e d, 15 < d → w s c x e d = 0

theorem pack_addF (W n : ℕ) (f g : ℕ → ℕ) : pack W n f + pack W n g = pack W n fun j => f j + g j := by
  unfold pack; rw [← sum_add_distrib]; exact sum_congr rfl fun _ _ => by ring
theorem pack_sumF (W n k : ℕ) (f : ℕ → ℕ → ℕ) : ∑ a ∈ range k, pack W n (f a) = pack W n fun j => ∑ a ∈ range k, f a j := by
  unfold pack; rw [sum_comm]; exact sum_congr rfl fun _ _ => by rw [sum_mul]
theorem pack_mulF (W n c : ℕ) (f : ℕ → ℕ) : pack W n f * c = pack W n fun j => f j * c := by
  unfold pack; rw [sum_mul]; exact sum_congr rfl fun _ _ => by ring

section
attribute [local instance 10] Classical.propDecidable
variable {Om : Type} [Fintype Om] [Nonempty Om] {dg : Om → Fin 4 → ℕ} {cp : Fin 4 → ℕ} {N m mo W q Pw : ℕ} {nm : ℕ → ℕ → ℕ → ℕ}

theorem lwU_top {sc : ℚ → ℕ} (hD : ∀ x, sc x ≤ 15) {Z : Type} [Fintype Z] [DecidableEq Z] (M : Finset Z) (l : L16) (x e : ℕ) {d : ℕ} (hd : ¬ d ≤ 15) : lwU dg m sc mo M l x e d = 0 := by
  refine (umean_congr fun r => (umean_congr fun v => if_neg fun hh => hd ?_).trans (umean_const (A := M → Om) 0)).trans (umean_const (A := Z → L16) 0)
  rw [← hh.2.2]
  unfold sc8
  split_ifs
  · omega
  · exact hD _
/-- Round 1: rows by owner load, at most 8. -/
theorem kin1_ok (H : NmOK dg cp N m mo W q nm) (hm : 1 ≤ m) {sc : ℚ → ℕ} (hsc : ∀ T, 1 ≤ T → T ≤ N → sc ((T : ℚ) / N) = sN N T) (hD : ∀ x, sc x ≤ 15) (hP : N ^ (m + 7) ≤ 2 ^ (Pw - 2)) (hP2 : 34 ≤ Pw) (hq : q ≤ 28) (hW : 16 ^ q * N ^ (m + 7) < 2 ^ W) (h : 4 * q + 33 + (Pw - 32) < W) :
    KOK W q (fun s => min s 8 + 1) (kin1 (W * 16) (2 ^ (W * 16) - 1) (ones W (16 * (q + 1)) * (2 ^ (Pw - 32) - 1)) (Pw - 32) (ones W (16 * (q + 1)) * (2 ^ (W - (Pw - 32)) - 1))
      (rl (q + 1) fun s => rl (min s 8 + 1) fun a => rl (s + 1) fun x => nm s a x * fcE Pw N m a)) (fun s a => wL W (Pw - 32) fun x => nm s a x * fcE Pw N m a) ∧
    ∀ {Z : Type} [Fintype Z] [DecidableEq Z] (M : Finset Z) (l : L16), ∀ s ≤ q, Fintype.card Z = s → ∀ x e, x + e ≤ s → ∀ d, lwU dg m sc mo M l x e d * (16 ^ s * 2 ^ 32) ≤ (wL W (Pw - 32) (fun x => nm s (min M.card 8) x * fcE Pw N m (min M.card 8)) x e d : ℕ) := by
  have hW0 : 0 < W := by omega
  have eP : 2 ^ Pw + 2 ^ (Pw - 2) = 2 ^ (Pw - 32) * (2 ^ 32 + 2 ^ 30) := by rw [mul_add, ← pow_add, ← pow_add]; congr 2 <;> omega
  have R : ∀ s ≤ q, ∀ a < min s 8 + 1, _ := fun s hs a ha =>
    row_ok (sh := Pw - 32) hW0 hs hq h (L := fun x => nm s a x * fcE Pw N m a) ((lawF H hm hsc hP hW hs).1 a (by omega) (by omega)).1 (eP ▸ ((lawF H hm hsc hP hW hs).1 a (by omega) (by omega)).2)
  refine ⟨⟨fun s hs => ?_, fun s hs a ha => (R s hs a ha).2.2, fun s c x e d hd => if_neg (by omega)⟩, fun {Z} _ _ M l s hs hZ x e hx d => ?_⟩
  · unfold kin1
    rw [mp_rl, nth_rl _ _ (Nat.lt_succ_of_le hs), mp_rl]
    refine rl_congr rfl fun a ha => ?_
    rw [force_eq, tb_rl]
    refine rl_congr (by simp [rl]) fun x hx => ?_
    simp only [rl, List.length_map, List.length_range] at hx
    rw [nth_rl _ _ hx, ← (R s hs a ha).2.1 x (by omega)]
    congr 1
    simp only [rl, List.length_map, List.length_range, Nat.sub_eq]; omega
  · by_cases hd : d ≤ 15
    swap
    · rw [lwU_top hD M l x e hd, zero_mul]; exact Nat.cast_nonneg _
    have hMs : M.card ≤ s := hZ ▸ card_le_univ M
    have L := (lawF H hm hsc hP hW hs).2 M l hZ x e d hx hd
    unfold wL
    rw [if_pos hd, (R s hs (min M.card 8) (by omega)).1 x (by omega) _ (by omega)]
    refine le_trans ?_ (le_cdv _ _)
    rw [le_div_iff₀ (by positivity)]
    refine le_trans (le_of_eq ?_) L
    have : (2 : ℚ) ^ Pw = 2 ^ 32 * 2 ^ (Pw - 32) := by rw [← pow_add]; congr 1; omega
    rw [this]; ring

/-! ### Round 0 -/
/-- Weight of own load `a` (8: at least 8) among `s` with two first owners. -/
def cw (s a : ℕ) : ℕ := if a ≤ 7 then s.choose a else ∑ j ∈ range (s - 7), s.choose (8 + j)
theorem sum_cw (s : ℕ) (f : ℕ → ℕ) : ∑ a ∈ range (min s 8 + 1), f a * cw s a = ∑ a ∈ range (s + 1), f (min a 8) * s.choose a := by
  rcases Nat.lt_or_ge s 8 with h | h
  · rw [min_eq_left h.le]
    refine sum_congr rfl fun a ha => ?_
    rw [mem_range] at ha
    unfold cw; rw [if_pos (by omega), min_eq_left (by omega)]
  · rw [min_eq_right h, sum_range_succ, show s + 1 = 8 + (s - 7) by omega, sum_range_add]
    refine congrArg₂ (· + ·) ?_ ?_
    · refine sum_congr rfl fun a ha => ?_
      rw [mem_range] at ha
      unfold cw; rw [if_pos (by omega), min_eq_left (by omega)]
    · unfold cw; rw [if_neg (by omega), mul_sum]
      exact sum_congr rfl fun a _ => by rw [min_eq_right (show 8 ≤ 8 + a by omega)]
/-- Mixed row `i` from rows `f a`. -/
def mxF (q s i : ℕ) (f : ℕ → ℕ) : ℕ := if i = 0 then f (min s 8) * 2 ^ q else (∑ a ∈ range (min s 8 + 1), f a * cw s a) * 2 ^ (q - s)
theorem mixK_eq {q s i : ℕ} (hs : s ≤ q) (hi : i < 2) (v : ℕ → ℕ → ℕ) {x : ℕ} (hx : x ≤ s) : mixK q s i (chT q) (rl (min s 8 + 1) fun a => rl (s + 1) (v a)) x = mxF q s i fun a => v a x := by
  have c8 : cond (Nat.ble s 8) s 8 = min s 8 := by rw [cond_ble]; split_ifs <;> omega
  unfold mixK mxF
  match i, hi with
  | 0, _ =>
    change Nat.shiftLeft _ q = _
    rw [if_pos rfl, c8, nth_rl _ _ (by omega), nth_rl _ _ (by omega), shl]
  | 1, _ =>
    change Nat.shiftLeft _ (q - s) = _
    rw [if_neg one_ne_zero, shl, sumv_eq, c9_eq]
    congr 1
    refine sum_congr rfl fun a ha => ?_
    rw [mem_range] at ha
    rw [nth_rl _ _ ha, nth_rl _ _ (by omega), cond_ble, chT_nth hs, sumv_eq]
    unfold cw
    refine congrArg (v a x * ·) ?_
    split_ifs
    · rfl
    · exact sum_congr rfl fun j _ => chT_nth hs _

theorem mxF_sum (q s i : ℕ) {ι : Type} (S : Finset ι) (f : ℕ → ι → ℕ) : ∑ j ∈ S, mxF q s i (fun a => f a j) = mxF q s i fun a => ∑ j ∈ S, f a j := by
  unfold mxF
  split_ifs
  · rw [sum_mul]
  · rw [← sum_mul, sum_comm]; simp only [sum_mul]
theorem mxF_le {q s i B : ℕ} (hs : s ≤ q) {f : ℕ → ℕ} (hf : ∀ a ≤ 8, a ≤ s → f a ≤ B) : mxF q s i f ≤ B * 2 ^ q := by
  unfold mxF
  split_ifs
  · exact Nat.mul_le_mul_right _ (hf _ (by omega) (by omega))
  · rw [sum_cw]
    have : ∑ a ∈ range (s + 1), f (min a 8) * s.choose a ≤ B * 2 ^ s := by
      rw [← Nat.sum_range_choose, mul_sum]
      exact sum_le_sum fun a ha => Nat.mul_le_mul_right _ (hf _ (by omega) (by rw [mem_range] at ha; omega))
    refine (Nat.mul_le_mul_right _ this).trans (le_of_eq ?_)
    rw [mul_assoc, ← pow_add]; congr 2; omega
theorem mxF_pack {q s i W n : ℕ} {g : ℕ → ℕ} {f : ℕ → ℕ → ℕ} (h : ∀ a ≤ 8, a ≤ s → g a = pack W n (f a)) : mxF q s i g = pack W n fun j => mxF q s i fun a => f a j := by
  unfold mxF
  split_ifs
  · rw [h _ (by omega) (by omega), pack_mulF]
  · rw [← pack_mulF, ← pack_sumF]
    congr 1
    refine sum_congr rfl fun a ha => ?_
    rw [mem_range] at ha
    rw [h a (by omega) (by omega), pack_mulF]

/-- Exact law with the owners of the group among `g` first owners, the target's being `e0`. -/
noncomputable def lwG (dg : Om → Fin 4 → ℕ) (m : ℕ) (sc : ℚ → ℕ) (mo : ℕ) {g : ℕ} (e0 : Fin g) (Z : Type) [Fintype Z] [DecidableEq Z] (l : L16) (x e d : ℕ) : ℚ :=
  umean (Z → Fin g) fun c => lwU dg m sc mo (univ.filter fun i => c i = e0) l x e d

theorem mix2 {Z : Type} [Fintype Z] [DecidableEq Z] (e0 : Fin 2) (F : ℕ → ℚ) : umean (Z → Fin 2) (fun c => F (univ.filter fun i => c i = e0).card) * 2 ^ Fintype.card Z = ∑ a ∈ range (Fintype.card Z + 1), F a * (Fintype.card Z).choose a := by
  let E : (Z → Fin 2) ≃ Finset Z := ⟨fun c => univ.filter fun i => c i = e0, fun S i => if i ∈ S then e0 else 1 - e0, fun c => by
      funext i
      have : ∀ a b : Fin 2, (if a = b then b else 1 - b) = a := by decide
      simpa using this (c i) e0, fun S => by
      ext i
      have : ∀ b : Fin 2, 1 - b ≠ b := by decide
      by_cases h : i ∈ S <;> simp [h, this]⟩
  unfold umean
  rw [Fintype.card_fun, Fintype.card_fin]
  push_cast
  rw [div_mul_cancel₀ _ (by positivity), Fintype.sum_equiv E (fun c => F (univ.filter fun i => c i = e0).card) (fun S => F S.card) fun c => rfl, ← Finset.powerset_univ, Finset.sum_powerset_apply_card, card_univ]
  exact sum_congr rfl fun a _ => by rw [nsmul_eq_mul, mul_comm]

/-- Round 0: row `g - 1` for `g` first owners per group. -/
theorem kin0_ok (H : NmOK dg cp N m mo W q nm) (hm : 1 ≤ m) {sc : ℚ → ℕ} (hsc : ∀ T, 1 ≤ T → T ≤ N → sc ((T : ℚ) / N) = sN N T) (hD : ∀ x, sc x ≤ 15) (hP : N ^ (m + 7) ≤ 2 ^ (Pw - 2)) (hP2 : 34 ≤ Pw) (hq : q ≤ 28) (hW : 16 ^ q * N ^ (m + 7) < 2 ^ W) (h : 4 * q + 33 + (Pw - 32 + q) < W) :
    KOK W q (fun _ => 2) (kin0 q (W * 16) (2 ^ (W * 16) - 1) (ones W (16 * (q + 1)) * (2 ^ (Pw - 32 + q) - 1)) (Pw - 32 + q) (ones W (16 * (q + 1)) * (2 ^ (W - (Pw - 32 + q)) - 1)) (chT q)
      (rl (q + 1) fun s => rl (min s 8 + 1) fun a => rl (s + 1) fun x => nm s a x * fcE Pw N m a)) (fun s i => wL W (Pw - 32 + q) fun x => mxF q s i fun a => nm s a x * fcE Pw N m a) ∧
    ∀ {g : ℕ} (e0 : Fin g) (Z : Type) [Fintype Z] [DecidableEq Z] (l : L16), g = 1 ∨ g = 2 → ∀ s ≤ q, Fintype.card Z = s → ∀ x e, x + e ≤ s → ∀ d, lwG dg m sc mo e0 Z l x e d * (16 ^ s * 2 ^ 32) ≤ (wL W (Pw - 32 + q) (fun x => mxF q s (g - 1) fun a => nm s a x * fcE Pw N m a) x e d : ℕ) := by
  have hW0 : 0 < W := by omega
  have eP : (2 ^ Pw + 2 ^ (Pw - 2)) * 2 ^ q = 2 ^ (Pw - 32 + q) * (2 ^ 32 + 2 ^ 30) := by rw [mul_add, add_mul, ← pow_add, ← pow_add, ← pow_add, ← pow_add]; congr 2 <;> omega
  have R : ∀ s ≤ q, ∀ i < 2, _ := fun s hs i hi =>
    row_ok (sh := Pw - 32 + q) hW0 hs hq h (L := fun x => mxF q s i fun a => nm s a x * fcE Pw N m a) (F := fun x j => mxF q s i fun a => fL W Pw N m nm s a x j)
      (fun x hx => mxF_pack fun a h1 h2 => ((lawF H hm hsc hP hW hs).1 a h1 h2).1 x hx) (by
        unfold rowT
        rw [sum_congr rfl fun x _ => mxF_sum q s i _ fun a j => fL W Pw N m nm s a x j, mxF_sum, ← eP, ← mul_assoc]
        exact mxF_le hs fun a h1 h2 => ((lawF H hm hsc hP hW hs).1 a h1 h2).2)
  refine ⟨⟨fun s hs => ?_, fun s hs i hi => (R s hs i hi).2.2, fun s c x e d hd => if_neg (by omega)⟩, fun {g} e0 Z _ _ l hg s hs hZ x e hx d => ?_⟩
  · unfold kin0
    rw [tb_rl, nth_rl _ _ (Nat.lt_succ_of_le hs), tb_rl]
    refine rl_congr rfl fun i hi => ?_
    rw [tb_rl]
    refine rl_congr rfl fun x hx => ?_
    have hx' : x ≤ s := Nat.lt_succ_iff.mp hx
    rw [nth_rl _ _ (Nat.lt_succ_of_le hs), mixK_eq hs hi (fun a x => nm s a x * fcE Pw N m a) hx', ← (R s hs i hi).2.1 x hx']
    congr 1
    simp only [Nat.sub_eq]; omega
  · by_cases hd : d ≤ 15
    swap
    · have : ∀ c : Z → Fin g, lwU dg m sc mo (univ.filter fun i => c i = e0) l x e d = 0 := fun c => lwU_top hD _ l x e hd
      have ne : Nonempty (Fin g) := ⟨e0⟩
      have z : lwG dg m sc mo e0 Z l x e d = 0 := (umean_congr this).trans (umean_const (A := Z → Fin g) 0)
      rw [z, zero_mul]; exact Nat.cast_nonneg _
    have L := fun M : Finset Z => (lawF H hm hsc hP hW hs).2 M l hZ x e d hx hd
    have hi : g - 1 < 2 := by omega
    unfold wL
    rw [if_pos hd, (R s hs (g - 1) hi).1 x (by omega) _ (by omega)]
    refine le_trans ?_ (le_cdv _ _)
    rw [le_div_iff₀ (by positivity)]
    have p1 : (2 : ℚ) ^ (Pw - 32 + q) * 2 ^ 32 = 2 ^ Pw * 2 ^ q := by rw [← pow_add, ← pow_add]; congr 1; omega
    have e1 : lwG dg m sc mo e0 Z l x e d * (16 ^ s * 2 ^ 32) * 2 ^ (Pw - 32 + q) = umean (Z → Fin g) (fun c => lwU dg m sc mo (univ.filter fun i => c i = e0) l x e d * (16 ^ s * 2 ^ Pw)) * 2 ^ q := by
      rw [umean_mul_right]; unfold lwG
      linear_combination (umean (Z → Fin g) fun c => lwU dg m sc mo (univ.filter fun i => c i = e0) l x e d) * 16 ^ s * p1
    rw [e1]
    have ne : Nonempty (Fin g) := ⟨e0⟩
    refine (mul_le_mul_of_nonneg_right (umean_mono fun c => L _) (by positivity)).trans ?_
    rcases hg with rfl | rfl
    · have all : ∀ c : Z → Fin 1, (univ.filter fun i => c i = e0).card = s := fun c => by rw [← hZ, ← card_univ]; congr 1; ext i; simp [Subsingleton.elim (c i) e0]
      simp only [all, umean_const]
      unfold mxF; rw [if_pos rfl]; push_cast; exact le_rfl
    · have M := mix2 (Z := Z) e0 fun a => (fL W Pw N m nm s (min a 8) x (16 * e + (15 - d)) : ℚ)
      rw [hZ] at M
      have p2 : (2 : ℚ) ^ q = 2 ^ s * 2 ^ (q - s) := by rw [← pow_add]; congr 1; omega
      rw [p2, ← mul_assoc, M]
      unfold mxF; rw [if_neg (by norm_num), sum_cw s fun a => fL W Pw N m nm s a x (16 * e + (15 - d))]
      push_cast; exact le_rfl
end
end P512E
